using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class MarchwickiCentreGapDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/MarchwickiCentreGap.";
    private static LibraryNoteRef Source => LibraryNoteRef.Create("D5/L/Analysis/marchwicki2026centrecantorval");
    private static Formula V(string name) => F.Id(name);
    private static Formula Par(Formula f) => Seq(Open, f, Close);
    private static Formula Arr => Seq(Sp, Rightarrow, Sp);
    private static Formula Nat => Seq(Mathbb, Grp(V("N")));
    private static Formula Real => Seq(Mathbb, Grp(V("R")));
    private static Formula Interior => Call("interior", Seq(V("C"), Minus, V("C")));
    private static Formula Tail => Call("tail", V("x"), V("n"));
    private static Formula Term => Call("x", V("n"));

    private static Formula ClaimBody() => new Formula.Aligned([
        Seq(Forall, Sp, V("x"), Colon, Sp, Nat, Sp, To, Sp, Real, Comma, Sp,
            Par(Seq(Forall, Sp, V("n"), Comma, Sp, D(0), Lt, Term)), Arr,
            Call("Summable", V("x")), Arr, Call("tsum", V("x")), Eq, D(1), Arr),
        Seq(Par(Seq(Forall, Sp, V("n"), Comma, Sp, Tail, Lt, Term)), Arr,
            Operatorname, Grp(V("let")), Sp, V("C"), Sp, Colon, Eq, Sp, Call("achievement", V("x")), Sp, Operatorname, Grp(V("in"))),
        Seq(Call("Nonempty", Interior), Arr,
            Neg, Call("finiteIntervals", Seq(V("C"), Minus, V("C"))), Arr),
        Seq(Par(Seq(Exists, Sp, V("N"), Comma, Sp, Forall, Sp, V("n"), Sp, Geq, Sp, V("N"), Comma, Sp,
            Call("runningGap", V("x"), V("n")), Lt, Tail)), Arr, D(0), Sp, InMacro, Sp, Interior)
    ]);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A normalized two-term multigeometric series refutes Marchwicki's Question 5.1.",
        H("Cantorval differences with gaps accumulating at zero"),
        Blocks(
            Paragraph(Text("Jacek Marchwicki asks in Question 5.1 of arXiv:2612.25562v1 whether eventual strict inequality between the running minimum gap and the tail forces zero into the interior of a central Cantor set's Cantorval difference.")),
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Owner + "claim"),
                H("Marchwicki's implication"),
                StatementSource.FromAuthor(Disp(Seq(V("claim"), Sp, Leftrightarrow, Sp, ClaimBody()))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("All sequence indices start at zero. The tail at n is the sum of terms with index strictly greater than n. The running gap at n is the minimum of the term minus its tail over indices zero through n. The achievement set consists of actual HasSum values for arbitrary subsets of the original indices.")),
                    Paragraph(Text("Section 1.3 identifies central Cantor sets with normalized fast-convergent achievement sets. Sections 1.1 and 1.4 give the equivalent Cantorval criterion used here. The difference is a translate of the achievement set of the doubled sequence, so it must have nonempty interior and fail to be a finite union of intervals. The predicate finiteIntervals uses finite families of OrdConnected sets and allows all interval endpoint conventions."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Owner + "result"),
                H("Refutation of the implication"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, V("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Set q = 1/9. At indices 2n and 2n + 1 the witness terms are (60/13) q^(n+1) and (44/13) q^(n+1). Their sum over all blocks is one. In units of q^(n+1), the two tails are 57/13 and 1, and the two term-minus-tail gaps are 3/13 and 31/13. The gap at 2n bounds the running minimum at both indices and is strictly below either tail.")),
                    Paragraph(Text("Independent Boolean choices in each of the two subsums give signed digits 15ε + 11η with ε and η in {−1, 0, 1}. Conversely each signed digit has such a pair of Boolean choices. The summable block regrouping gives C − C = (4/117) K, where K is the set of signed-digit series starting at exponent zero.")),
                    Paragraph(Text("The signed-digit series map is continuous by a uniform geometric bound on its terms. Its domain is compact, so K and A = qK are compact. The digits cover every residue modulo nine. Given a point a + z with a in A and z an integer, prefix the digit congruent to z modulo nine to show that q(a + z) again belongs to A plus the integers. This closed set contains all integer grids with denominators 9^n and hence covers the real line. Baire category applied to the closed integer translates yields nonempty interior for A, and scaling transfers it to C − C. This uses Kenyon's residue criterion as presented in Marchwicki's Lemma 2.3.")),
                    Paragraph(Text("The two-digit prefix integers avoid 41 through 46. The remaining tail bounds exclude the open interval (173/36, 175/36) from K. If |y| < 3/4 and y belongs to K, the first digit vanishes and 9y belongs to K. Thus every q^n copy of the gap is disjoint from K. The excluded points (29/6) q^(n+1) lie between included points 4q^(n+1) and 4q^n and tend to zero. An interval containing two distinct included points must also contain an excluded point, so finitely many intervals cannot cover the set."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("marchwicki-2026-question-5-1"),
                    ResolutionKind.Refuted)))));
}
