# agda2antt-cubical-slips

What `tools/agda2antt` emits for its fixture development `tools/agda2antt/fixtures/cubical-slips`: shapes of Agda code over the cubical library for which the converter once printed text that AnTT admitted and that meant something else.
Every module here but `Cubical.Core.Everything` is generated: its text below the `-- expect: accept` line is the converter's output, compared byte for byte by the converter's test `the_cubical_slips_fixture_emits_the_library_antt_s_fixture_gate_admits`.
