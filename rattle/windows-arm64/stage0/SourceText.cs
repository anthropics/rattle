// Convert byte lists to the reference prelude's 'text' only when each
// character is its own UTF-8 byte. Never decode arbitrary bytes as Unicode.
using System;
using System.Text;
using System.Text.RegularExpressions;

namespace WinStage0
{
    public static class SourceText
    {
        private static bool Literal(byte b) => b == 10 || (b >= 32 && b <= 126);

        private static void Append(StringBuilder output, byte b)
        {
            if (b == 10) output.Append("\\n");
            else
            {
                if (b == '"' || b == '\\') output.Append('\\');
                output.Append((char)b);
            }
        }

        // Every source byte is either quoted and escaped or a decimal
        // integer. Split non-ASCII runs on byte boundaries, even inside a
        // multi-byte character. flat_map reconstructs the original bytes.
        public static string Source(byte[] input)
        {
            if (input.Length == 0) return "[]";
            var result = new StringBuilder("(flat_map (λ chunk. chunk) [ ");
            for (int i = 0; i < input.Length;)
            {
                if (i != 0) result.Append(",\n  ");
                int start = i;
                if (Literal(input[i]))
                {
                    result.Append("text \"");
                    while (i < input.Length && Literal(input[i]) && i - start < 4096)
                        Append(result, input[i++]);
                    result.Append('"');
                }
                else
                {
                    result.Append("[ ");
                    while (i < input.Length && !Literal(input[i]) && i - start < 64)
                    {
                        if (i != start) result.Append(", ");
                        result.Append((int)input[i++]);
                    }
                    result.Append(" ]");
                }
            }
            return result.Append(" ])").ToString();
        }

        // Only rewrite complete, closed lists in an unquoted normal form.
        // Leave other terms, mixed byte lists and any quoted input alone.
        private static readonly Regex Bytes = new Regex(
            @"(?<=\(|= |, )(?:(?:10|3[2-9]|[4-9][0-9]|1[01][0-9]|12[0-6]) ∷ ){4,}\[\]",
            RegexOptions.Compiled | RegexOptions.CultureInvariant);

        public static string Compact(string items)
        {
            if (items.Contains('"') || items.Contains('\'') || items.Contains('‹')) return items;
            return Bytes.Replace(items, match =>
            {
                string list = match.Value;
                var text = new StringBuilder("text \"");
                for (int i = 0; i < list.Length - 2; i += 3)
                {
                    int value = 0;
                    while (list[i] != ' ') value = value * 10 + list[i++] - '0';
                    Append(text, (byte)value);
                }
                return text.Append('"').ToString();
            });
        }
    }
}
