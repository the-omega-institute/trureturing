using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence;

internal sealed class SmirnovDivisibilityRunsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/SmirnovDivisibilityRuns.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/smirnov2026divisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Smirnov's maximal initial Fibonacci–Tribonacci divisibility run tends to infinity as the seed box grows.",
        H("Unbounded Fibonacci–Tribonacci Divisibility Runs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("smirnov-divisibility-run-maximum"),
                DeclarationHandle.Create(Prefix + "E"),
                H("The seed-box maximum"),
                StatementSource.FromAuthor(Disp(Seq(
                    App("E", F.Id("B")), Eq, Operatorname, Grp(F.Id("max")),
                    Underscore, Grp(F.Id("s"), Sp, InMacro, Sp, F.Id("C"),
                        Underscore, Grp(F.Id("B"))), Sp, App("L", F.Id("s"))))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("For a positive natural B, the finite set C_B contains "
                        + "each integer quintuple (x,y,a,b,c) with all coordinates between −B and B, "
                        + "with (x,y) different from (0,0) and (a,b,c) different from (0,0,0). "
                        + "There is no primitivity condition on either tuple. At B = 0 the empty maximum "
                        + "is defined as zero.")),
                    Paragraph(Text("The denominator recurrence has P(1)=x and P(2)=y, with each "
                        + "subsequent term the sum of the preceding two. The numerator recurrence has "
                        + "Q(1)=a, Q(2)=b and Q(3)=c, with each subsequent term the sum of the preceding "
                        + "three. The Lean recurrences count from index zero, so index i represents "
                        + "paper index i+1.")),
                    Paragraph(Text("L(s) is the supremum in the extended natural numbers of the "
                        + "lengths ℓ for which P(n) is nonzero and divides Q(n) in the integers at every "
                        + "index 1 through ℓ. Length zero is allowed. A zero P(n) ends the run. "
                        + "An infinite run would have length ∞. Smirnov's Theorem 1 rules that out for "
                        + "the admissible seeds. The construction below proves its own finiteness."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("smirnov-divisibility-runs-unbounded"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The eventual bound for every length"),
                StatementSource.FromAuthor(ResultFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Section 7 asks whether E(B) tends to infinity. For a target r, "
                        + "let Mᵣ be the product F(1)⋯F(r) of the positive-index Fibonacci numbers, "
                        + "with the empty product equal to one. Choose (1,1,Mᵣ,Mᵣ,Mᵣ), which belongs "
                        + "to every C_B with B ≥ Mᵣ. The denominator is F(n), and the numerator is Mᵣ "
                        + "times the Tribonacci sequence seeded by (1,1,1). Each of the first r "
                        + "denominators divides Mᵣ.")),
                    Paragraph(Text("Every term of the unit-seeded Tribonacci sequence is odd. "
                        + "At index n = 3·2^(Mᵣ+1), Lang's dyadic divisibility theorem supplies "
                        + "the divisor 2^(Mᵣ+3) of F(n). If F(n) divided the numerator there, "
                        + "coprimality with the odd factor would force 2^(Mᵣ+3) to divide Mᵣ, "
                        + "which is positive and smaller. Thus the witness has a finite run of "
                        + "length at least r and the same witness gives the bound at every B ≥ Mᵣ.")),
                    Paragraph(Text("The threshold proof also gives the real-B interpretation because "
                        + "membership in the integer seed box depends only on the floor of B. "
                        + "A matching growth rate for E(B) and further counting asymptotics remain open here."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("smirnov-2026-divisibility-runs"),
                    ResolutionKind.Proved)))));

    private static Formula App(string name, Formula argument) =>
        new Formula.Apply(F.Id(name), [argument]);

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula ResultFormula()
    {
        var r = F.Id("r");
        var b0 = Seq(F.Id("B"), Underscore, Grp(D(0)));
        var b = F.Id("B");
        return Disp(Seq(Forall, Sp, r, Sp, InMacro, Sp, Naturals(), Comma, Sp,
            Exists, Sp, b0, Sp, InMacro, Sp, Naturals(), Comma, Sp,
            Open, D(1), Sp, Le, Sp, b0, Sp, Land, Sp,
            Open, Forall, Sp, b, Sp, InMacro, Sp, Naturals(), Comma, Sp,
            b0, Sp, Le, Sp, b, Sp, Rightarrow, Sp, r, Sp, Le, Sp, App("E", b), Close, Close));
    }
}
