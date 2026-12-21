# 2. The cost is in compiling or confirming a match

*[The index](../slow-checks.md) has the looks and the words.*

**Symptom.**
`confirmation` or `clauses` is the largest phase.
A refusal says "56% went to confirming the compiled clauses, 36% to compiling the clauses, … that is work on this declaration's clauses".

**Why.**
AnTT reads a clause's right-hand side twice, and the kernel checks it twice: in the compiled function, and in the clause's equation (`elaborator/s6-what-the-kernel-is-asked.md`).
The phase says where the cost is, not that there is something to cure.

**Test.**
Hoist the longest right-hand side, as below, and take look 1 again: its share of E and of K should fall to half.

**Cure.**

```
sum (cons x r) = add (costly term of x) (sum r)   -- before

-- hoist the term, or the whole right-hand side, into a top-level definition with only variables on its left
seen x = costly term of x
sum (cons x r) = add (seen x) (sum r)
```

| `E2Long`: one right-hand side of 64 uses of `trans` | E | K |
