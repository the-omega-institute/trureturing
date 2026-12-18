using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class MarchwickiOddCentreDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/MarchwickiOddCentre.";
    private static LibraryNoteRef Source => LibraryNoteRef.Create("D5/L/Analysis/marchwicki2026centrecantorval");
    private static Formula V(string name) => F.Id(name);
    private static Formula Par(Formula f) => Seq(Open, f, Close);
    private static Formula Arr => Seq(Sp, Rightarrow, Sp);
    private static Formula Nat => Seq(Mathbb, Grp(V("N")));
    private static Formula Real => Seq(Mathbb, Grp(V("R")));
    private static Formula Term => Call("a", V("n"));
    private static Formula Next => Seq(V("p"), Plus, D(1));
    private static Formula AtCentre(Formula power) =>
        Seq(new Formula.Fraction(power, D(2)), Sp, InMacro, Sp,
            Call("interior", Call("minkowski", power, V("C"))));

    private static Formula ClaimBody() => new Formula.Aligned([
        Seq(Forall, Sp, V("p"), Colon, Sp, Nat, Comma, Sp,
            D(5), Sp, Leq, Sp, V("p"), Arr, Call("Odd", V("p")), Arr),
        Seq(Forall, Sp, V("a"), Colon, Sp, Nat, Sp, To, Sp, Real, Comma, Sp,
            Par(Seq(Forall, Sp, V("n"), Comma, Sp, D(0), Lt, Term)), Arr,
            Call("Summable", V("a")), Arr, Call("tsum", V("a")), Eq, D(1), Arr),
        Seq(Par(Seq(Forall, Sp, V("n"), Comma, Sp, Call("tail", V("a"), V("n")), Lt, Term)), Arr,
            Operatorname, Grp(V("let")), Sp, V("C"), Sp, Colon, Eq, Sp,
            Call("achievement", V("a")), Sp, Operatorname, Grp(V("in"))),
        Seq(AtCentre(V("p")), Arr, AtCentre(Next))
    ]);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For each odd power at least five, a central Cantor set has a centre interval in that Minkowski power and gaps accumulating at the centre of the next power.",
        H("Odd Minkowski powers with a centre interval"),
        Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Owner + "claim"),
                H("The first implication in Marchwicki's Question 4.8"),
                StatementSource.FromAuthor(Disp(Seq(V("claim"), Sp, Leftrightarrow, Sp, ClaimBody()))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Section 1.3 of arXiv:2612.25562v1 identifies central Cantor sets with achievement sets of normalized fast-convergent positive series. The tail at n starts at n + 1. The achievement set uses the sums of subseries on arbitrary subsets of the original indices. The Minkowski power consists of sums of real-valued families indexed by Fin p with all values in C. Its centre is the real number p/2."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Owner + "result"),
                H("Refutation of the implication"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, V("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Put b = p + 1 = 2s, N = b³, and q = 1/N. The geometric blocks use weights b²(b − 1), b(b − 1), and b + 1. The weights sum to N + 1. Multiplying the exponent-zero terms by (1 − q)/(N + 1) gives the normalized achievement set D. Each coefficient in an m-fold sum counts the selected copies at that index. Choosing an initial segment of the m copies at each index realizes every coefficient sequence with values from zero to m.")),
                    Paragraph(Text("For pD the digits cover every residue modulo N. Choose the coefficient of the last weight first, then the middle and first coefficients using two further divisions by b. The digit series form a compact range by uniform geometric convergence. Prefixing a digit of the required residue shows that the compact range scaled by q plus the integers is closed under multiplication by q. This closed set contains the grids with denominators Nⁿ, so it covers the real line. Baire category and rescaling give interior for pD.")),
                    Paragraph(Text("For bD, subtracting s gives signed coefficients between −s and s. The leading nonzero coefficient bounds the absolute value of the digit below by b + 1. A digit below the maximum is also at least b + 1 below it. Twice the tail bound is strictly below b + 1, which leaves a gap below the maximum and forces the first digit of every sufficiently small member to vanish. Prepending zero blocks carries the gap toward the centre at every scale.")),
                    Paragraph(Text("Prepending zero blocks places a positive interior point u of pD below 1/2. With λ = 1/(b − 2u), prepend the term 1 − λ to the terms for λD. The resulting series has sum one and preserves strict fast convergence, including at its first term. The branch selecting the first term s times in the p-fold sum maps u to p/2. In the b-fold sum the same branch is the only one meeting a neighbourhood of s because λ(s + 1) < 1. Its gaps therefore accumulate at s."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("marchwicki-2026-question-4-8-first-implication"),
                    ResolutionKind.Refuted)))));
}
