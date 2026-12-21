


        Admitted,
        Admitted,
        Admitted,
        Axiom,
        CacheDirectory,
        CasesNotChecked,
        Cof,
        ConType,
        Data,
        Def,
        Deferred,
        Definition,
        Dim,
        ElimOnATerm,
        Field,
        FlexFlex,
        HasHoles,
        HasHoles,
        Hole,
        HolesLeft,
        Implicit,
        ImplicitBinders,
        Internal,
        LargeSolution,
        Level,
        Level,
        LevelNonUnitary,
        Lifted,
        MayNot,
        NeverHolds,
        None,
        NonLinear,
        NonPatternSpine,
        NotChecked,
        NotInvertible,
        NotKnown(why),
        NoTypesRecorded,
        Occurs,
        OccursUnread,
        PatternRead,
        Placeholder,
        Prf,
        ProbeNotJudged,
        Projected,
        Pruned,
        PruneIllTyped,
        Record,
        Refined,
        Rejected,
        Rejected,
        ResultDetermined,
        Scope,
        ScopeUnread,
        Set,
        SignatureNotAdmitted,
        Skipped,
        SolvedLate,
        StillRefused,
        StuckElimination,
        Tactic,
        TacticChoseData,
        TacticIdleEntry,
        TacticReadByOthers,
        Term,
        TermWaits,
        ThisRun,
        TypeNotKnown,
        UnderFace(face),
        UnfoldedSince,
        UnfoldingHelp,
        UnfoldsNothing,
        Universe,
        Unsolved,
        Value,
        VariableLikeAConstructor,
        WaitedFor,
        WaitingTerm,
        WhichRunIsTold,
        WithItsBlock,
    As, Infix, Infixl, Infixr, Type, I, F, Coe, Fcoe, Tcoe, Hcom, Com, Lambda, Arrow, Times, Colon, Eq, MapsTo, Bar, LBrack,
    AuxReport, DeclCounters, DeclMemory, DeclReport, DeclSteps, LargestTask, NotUsed, RecordFrom,
    Data, Record, Where, Module, Mutual, Deriving, Package, Use, Mod, Pub, Unfoldable, Abbreviation, Axiom, Unfold, Open, Unfolding, Ruleset, Let, In, Do, Elim,
    depends_on_axioms, notes, noted, auxiliary, reused, record, unfolding_help,
    enum ConstraintKind {
    enum DeclKind {
    enum EntryKind {
    enum HelpOutcome {
    enum NoteKind {
    enum OriginKind {
    enum RecordFrom {
    enum Signature {
    enum Status {
    enum Stuck {
    found_no_proof, under_what_is_shown, on_the_line,
    id, name, span, context, opened, opened_left_out, records, unfolding, cofibration, goal, boundary, probe, unreachable, normal_note, computed, by_shape, stated_lines, unfolded_lines,
    name, kind, span, signature, status, steps, spent, block_use, memory, counters, goals, obligations, errors, depends_on_unadmitted, assumed, depends_on_holes, depends_on_refused,
    outcome, added, shut, asks_still, leads_to, line, as_declared, of_an_abbreviation, runs, steps, refusal, with_use_lines, no_use_line, refused_alike, apart_at, of_a_mismatch,
    RBrack, Underscore, Rest, From,
    RecordUse, Status, Toil,
    uses, projections, stated_from, shows, waiting, decides, met_before_a_stop, counted, left_blank, parts,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
);
);
);
);
);
);
);
);
);
);
// (it is asked of the file that a report is of, which no copy makes)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! How a declaration's report is written as bytes for a later run of the same build ([`crate::wire`]). A type with private fields has its list in its own file.
use crate::elab::{DearCall, PhaseSteps, Spent};
use crate::report::*;
use crate::session::{
use crate::wire;
wire!(
wire!(
wire!(
wire!(
wire!(
wire!(
wire!(
wire!(
wire!(
wire!(
wire!(enum crate::token::Rw {
wire!(enum LineName { Here(name), Behind { of, declared } });
wire!(enum NotUsed { Stale { read, name }, Declined(why) });
wire!(enum RecordUse { NotAsked, NotFound { given }, NotInstalled { from, why }, Dropped { from }, Installed { from } });
wire!(never crate::elab::modules::BlockUse);
wire!(struct Asked { definition, mounted, declared_as, written_as, may_unfold, left_out, behind_package });
wire!(struct AuxReport { name, what, ty, body });
wire!(struct ByShape { lines, whole, out_of_scope, in_marks });
wire!(struct ConstraintRef { kind, lhs, rhs, cut, under, site, stuck, under_other_binders });
wire!(struct crate::ast::ImplicitBinder { name, instance });
wire!(struct DearCall { tactic, at, steps, gave_the_term });
wire!(struct DeclCounters { metas_created, metas_solved, elab_micros, kernel_micros });
wire!(struct DeclMemory { elaboration_peak_bytes, kernel_peak_bytes, elaboration_peak_charged_bytes, kernel_peak_charged_bytes });
wire!(struct DeclReport {
wire!(struct DeclSteps { elaboration, kernel, generated, largest_task, toil, phases });
wire!(struct Edit { edit, at, slot_type });
wire!(struct Entry { name, kind, ty, ty_lines, value, value_lines, value_is_spare, in_scope, note });
wire!(struct Face { face, term, lines, is_the_call });
wire!(struct FieldLine { labels, ty, implicit });
wire!(struct Goal {
wire!(struct LargestTask { elaboration, kernel });
wire!(struct Note { at, kind, message });
wire!(struct Obligation { id, span, origin, ty, constraints, decided_by, note });
wire!(struct Origin { kind, head, binder, from, site, describe });
wire!(struct OwnRow { doing, whose, steps, term });
wire!(struct PhaseSteps(steps));
wire!(struct Probe { fits, error, refusal, unchecked, owed });
wire!(struct Projection { variable, labels });
wire!(struct RecordInScope { variable, module, record, fields, left_out, paths, paths_are_whole, lent });
wire!(struct Refusal { kind, span, related, expected, actual });
wire!(struct Shown { glued, normal, cut, stated });
wire!(struct ShownHole { number, name, at });
wire!(struct Spent { of, unfolded, solved_late, tactic_calls, own_work });
wire!(struct Toil { elaboration, kernel });
wire!(struct UnfoldingHelp {
wire!(struct UseAs { declares, named, under });
wire!(struct Waiting { site, text });
});
});
});
});
};
