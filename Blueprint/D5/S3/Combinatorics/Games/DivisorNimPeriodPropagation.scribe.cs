using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Games;

internal sealed class DivisorNimPeriodPropagationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Games/DivisorNimPeriodPropagation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite blocks propagate through bounded mex recurrences with periodic forcing, "
            + "giving a positive eventual period.",
        H("Finite-memory mex period propagation"),
        Blocks(
            Describe.Lean(DescribeId.Create("singleton-value"),
                DeclarationHandle.Create(Prefix + "singleton_grundy"),
                H("The actual singleton value"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every positive natural n, the native Divisor Nim "
                    + "Grundy value of the singleton multiset containing n is n. All removals "
                    + "from one through n are legal, and its actual follower values are exactly "
                    + "zero through n minus one. Deletion leaves the empty board of value zero. "
                    + "Both the fixed-board existence argument and the gcd-six recurrence use "
                    + "this value when the sole fixed heap disappears."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bounded-mex-period"),
                DeclarationHandle.Create(Prefix + "bounded_mex_recurrence_eventually_periodic"),
                H("Positive eventual periods from finite memory"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let f be any natural-valued sequence, L a finite set of "
                    + "positive removed amounts at most D, and S a sequence of finite sets of "
                    + "natural numbers. Let N, D and B be arbitrary naturals and T positive. "
                    + "Assume that f is at most B from N onward and that S repeats after T "
                    + "from N onward. At every index at least N plus D, assume that f is the "
                    + "mex of S at that index together with f at every index minus a member "
                    + "of L. Then f has a positive eventual period. Empty L and zero D are "
                    + "included; there is no finite bound on the forcing values.")),
                    Paragraph(Text("A state is the complete D-entry block sampled at an index "
                        + "N plus a multiple of T. Its entries lie between zero and B, so two "
                        + "states agree. Strong induction propagates this equality: every "
                        + "lookback is positive and at most D, and both forcing sets have the "
                        + "same phase. The positive difference of the two sampled indices is "
                        + "an eventual period. In native Divisor Nim, induction on the fixed "
                        + "stone sum establishes the forcing period; the uniform bound and "
                        + "literal move recurrence establish the other premises."))), DescribeRole.Theorem)), []));
}
