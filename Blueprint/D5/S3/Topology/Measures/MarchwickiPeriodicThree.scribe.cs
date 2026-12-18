using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class MarchwickiPeriodicThreeDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/MarchwickiPeriodicThree.";
    private static LibraryNoteRef Source => LibraryNoteRef.Create("D5/L/Analysis/marchwicki2026centrecantorval");
    private static Formula V(string name) => F.Id(name);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula Arr => Seq(Sp, Rightarrow, Sp);
    private static Formula Nat => Seq(Mathbb, Grp(V("N")));
    private static Formula Int => Seq(Mathbb, Grp(V("Z")));
    private static Formula Real => Seq(Mathbb, Grp(V("R")));
    private static Formula Fin => Call("Fin", V("l"));
    private static Formula Bound(string name, Formula type) => Par(Seq(V(name), Sp, Colon, Sp, type));
    private static Formula AtCentre(Formula centre, Formula count) =>
        Seq(centre, Sp, InMacro, Sp, Call("interior", Call("minkowski", count, V("C"))));

    private static Formula ClaimBody() => new Formula.Aligned([
        Seq(Forall, Sp, Bound("a", Seq(Nat, Sp, To, Sp, Real)), Comma, Sp,
            Par(Seq(Forall, Sp, Bound("n", Nat), Comma, Sp, D(0), Lt, Call("a", V("n")))), Arr,
            Call("Summable", V("a")), Arr, Call("tsum", V("a")), Eq, D(1), Arr),
        Seq(Par(Seq(Forall, Sp, Bound("n", Nat), Comma, Sp,
            Call("tail", V("a"), V("n")), Lt, Call("a", V("n")))), Arr),
        Seq(Open, Exists, Sp, Bound("l", Nat), Comma, Sp, D(0), Lt, V("l"), Sp, Land, Sp,
            Exists, Sp, Bound("k", Seq(Fin, Sp, To, Sp, Int)), Sp, Bound("r", Real), Sp, Bound("c", Real), Comma),
        Seq(Par(Seq(Forall, Sp, Bound("i", Fin), Comma, Sp, D(0), Lt, Call("k", V("i")))),
            Sp, Land, Sp, D(0), Lt, V("r"), Sp, Land, Sp, V("r"), Lt, D(1), Sp, Land, Sp, D(0), Lt, V("c"),
            Sp, Land, Sp),
        Seq(Forall, Sp, Bound("n", Nat), Sp, Bound("i", Fin), Comma, Sp,
            Call("a", Seq(V("l"), Sp, Cdot, Sp, V("n"), Plus, Call("val", V("i")))), Eq,
            V("c"), Sp, Call("realCast", Call("k", V("i"))), Sp,
            new Formula.Power(V("r"), Seq(V("n"), Plus, D(1))), Close, Arr),
        Seq(Operatorname, Grp(V("let")), Sp, V("C"), Sp, Colon, Eq, Sp,
            Call("achievement", V("a")), Sp, Operatorname, Grp(V("in"))),
        Seq(AtCentre(new Formula.Fraction(D(3), D(2)), D(3)), Arr, AtCentre(D(2), D(4)))
    ]);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The complete periodic block (156, 47, 16) at ratio 1/64 gives a centre interval in the threefold sum and gaps accumulating at the centre of the fourfold sum.",
        H("A multigeometric counterexample at the third power"),
        Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Owner + "claim"),
                H("The implication in the multigeometric clause of Question 4.8"),
                StatementSource.FromAuthor(Disp(Seq(V("claim"), Sp, Leftrightarrow, Sp, ClaimBody()))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The series is positive, summable, has sum one, and each term exceeds the tail starting at the next index. "
                    + "It consists of a nonempty block of positive integer coefficients with positive scale c and ratio r in (0, 1). "
                    + "The first block uses exponent one. The achievement set takes sums over all subsets of the series indices. "
                    + "The m-fold Minkowski sum consists of sums of families indexed by Fin m with every value in C."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Owner + "result"),
                H("Refutation by a complete periodic block"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, V("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use q = 1/64 and weights 156, 47, 16 in that order. The unscaled geometric series starting at exponent one has total 73/21. Multiplication by 21/73 makes its sum one and gives C = (21/73) E(156, 47, 16; 1/64). In each block the three margins over the remaining tail are positive, so the series is strictly fast-convergent.")),
                    Paragraph(Text("Each digit in an m-fold sum records how many copies of each term are selected. For the third power the 64 digits cover all residues modulo 64. The unscaled exponent-one digit set K is compact, lies in [0, 73/7], and its integer translates cover the real line. The covering follows by prepending a digit of the required residue and taking limits of the resulting base-64 grid points.")),
                    Paragraph(Text("Among the nonzero integer shifts of 73/14, ten lie in the hull of K. In units of 1/14, a candidate numerator n can survive a first digit d only if 64n − 14d is still in the hull. Four steps leave no candidate. The complement of the union of nonzero translates is open and contained in K. It contains 73/14, which normalizes to 3/2.")),
                    Paragraph(Text("For the fourth power, subtract two from each digit coefficient. In the exponent-zero expansion the largest signed digit is 438 and the next largest is 422. The tail after the first digit has absolute value at most 146/21, leaving a gap containing 861/2. Every nonzero signed digit has absolute value at least 15, so the scaled gap points recur after any number of zero digits. After normalization and translation they approach 2 through points outside the fourfold sum."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("marchwicki-2026-question-4-8-multigeometric"),
                    ResolutionKind.Refuted)))));
}
