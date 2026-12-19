using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SetFamilies;

internal sealed class FourWiseHoleDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Combinatorics/SetFamilies/FourWiseHole";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum degree and equality case for a four-wise union downset with a three-point hole.",
        H("The three-point hole case"), Blocks(
            Paragraph(Text(
                "Each family consists of distinct subsets of Fin n. Covering means every point occurs. "
                + "A downset contains every subset of each member. The cross-deficit condition for four "
                + "members requires their union to miss at least one point. A three-point hole meets "
                + "each member in at most one point. The minimum degree is the least of the point degrees.")),
            Describe.Lean(DescribeId.Create("four-wise-hole-minimum-degree"),
                DeclarationHandle.Create(Gid + ".minimum_degree_of_three_point_hole"),
                H("Sharp degree bound"), StatementSource.FromAuthor(F.Disp(Statement())),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create(
                    "D5/L/SetFamilies/franklwang2026fourwiseunion")),
                Blocks(
                    Paragraph(Text(
                        "Take the three links indexed by the hole points and regard them as families "
                        + "on the complement of the hole. Their transversal unions miss at least two "
                        + "points. A single missing point gives a singleton that completes a union "
                        + "of four members covering the ground set. If no point is missing, "
                        + "repeat one of the three members to obtain such a union.")),
                    Paragraph(Text(
                        "The cross two-union product bound gives a link of size at most 2^(n-5). "
                        + "At equality all three links are the same powerset of the complement of "
                        + "two further points. The four-wise union condition and the degree threshold "
                        + "force the links through those two points to be the same powerset.")),
                    Paragraph(Text(
                        "The Brace–Daykin family consists of all subsets meeting the five fixed "
                        + "points at most once. Each of those five points has degree 2^(n-5). "
                        + "Every other point belongs to at least that many members."))),
                DescribeRole.Theorem)), []));

    private static Formula Statement()
    {
        var n = F.Id("n");
        var family = F.Id("F");
        var x = F.Id("x");
        var z = F.Id("Z");
        var bound = new Formula.Power(F.D(2), n);
        var degree = F.Seq(new Formula.Number(32), F.Sp, F.Cdot, F.Sp, Call("degree", family, x));
        var upper = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("x"),
            Call("Fin", n), F.Seq(degree, F.Sp, F.Le, F.Sp, bound));
        var attained = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("x"),
            Call("Fin", n), F.Seq(degree, F.Sp, F.Eq, F.Sp, bound));
        var lower = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("x"),
            Call("Fin", n), F.Seq(bound, F.Sp, F.Le, F.Sp, degree));
        var extremal = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("Z"),
            Call("SubsetOfFin", n), F.Seq(F.Lvert, F.Sp, z, F.Sp, F.Rvert, F.Sp, F.Eq, F.Sp,
                F.D(5), F.Sp, F.Land, F.Sp, family, F.Sp, F.Eq, F.Sp, Call("braceDaykin", z)));
        var equality = F.Seq(F.Open, attained, F.Close, F.Sp, F.Land, F.Sp, F.Open,
            lower, F.Close, F.Sp, F.Iff, F.Sp, extremal);
        var premises = F.Seq(Call("covering", family), F.Sp, F.Land, F.Sp,
            Call("downset", family), F.Sp, F.Land, F.Sp,
            Call("unionDeficit", family, F.D(4), F.D(1)), F.Sp, F.Land, F.Sp,
            Call("hasThreePointHole", family));
        var result = F.Seq(F.Open, premises, F.Close, F.Sp, F.Implies, F.Sp,
            F.Open, upper, F.Close, F.Sp, F.Land, F.Sp, F.Open, equality, F.Close);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), F.Id("Nat"),
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("F"), Call("Family", n), result));
    }

    private static Formula Call(string name, params Formula[] values) =>
        new Formula.Apply(F.Id(name), [.. values]);
}
