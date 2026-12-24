using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SetFamilies;

internal sealed class FourWiseLargeTripleDeficitDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Combinatorics/SetFamilies/FourWiseLargeTripleDeficit";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A strict minimum-degree bound for covering four-wise union families with triple deficit at least three.",
        H("The triple-deficit-three case"), Blocks(
            Paragraph(Text(
                "The degree of a point counts family members that contain it. Every point occurs, "
                + "the union of any four members omits a point, and the union of any three members "
                + "omits at least three points. Both union conditions allow repeated members.")),
            Describe.Lean(DescribeId.Create("four-wise-large-triple-deficit-minimum-degree"),
                DeclarationHandle.Create(Gid + ".minimum_degree_of_large_triple_deficit"),
                H("The degree bounds"), StatementSource.FromAuthor(F.Disp(Statement())),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create(
                    "D5/L/SetFamilies/franklwang2026fourwiseunion")),
                Blocks(
                    Paragraph(Text(
                        "The downward closure enlarges degrees and preserves both union conditions. "
                        + "The density estimate for covering families is 7/64. The proof compresses "
                        + "the family and proves this estimate together with a 1/16 estimate for "
                        + "shifted families whose triples omit at least four points.")),
                    Paragraph(Text(
                        "The quartic Walsh moment bounds the least degree in the downward closure. "
                        + "The scalar bound increases up to density 7/64 and gives the square-root "
                        + "expression. A rational lower bound on the square root gives the strict "
                        + "decimal estimate in the same conclusion."))),
                DescribeRole.Theorem)), []));

    private static Formula Statement()
    {
        var n = F.Id("n");
        var family = F.Id("F");
        var x = F.Id("x");
        var degree = Call("degree", family, x);
        var scale = new Formula.Fraction(new Formula.Power(F.D(2), n), new Formula.Number(32));
        var root = F.Seq(F.Sqrt, F.Grp(new Formula.Fraction(F.D(7), new Formula.Number(32))));
        var exact = F.Seq(new Formula.Fraction(F.D(7), F.D(4)), F.Sp, F.Cdot, F.Sp,
            F.Open, F.D(1), F.Sp, F.Minus, F.Sp, root, F.Close, F.Sp, F.Cdot, F.Sp, scale);
        var decimalBound = F.Seq(new Formula.Fraction(new Formula.Number(932), new Formula.Number(1000)),
            F.Sp, F.Cdot, F.Sp, scale);
        var bounds = F.Seq(degree, F.Sp, F.Le, F.Sp, exact, F.Sp, F.Land, F.Sp,
            degree, F.Sp, F.Lt, F.Sp, decimalBound);
        var witness = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("x"),
            Call("Fin", n), bounds);
        var premises = F.Seq(F.D(1), F.Sp, F.Le, F.Sp, n, F.Sp, F.Land, F.Sp,
            Call("covering", family), F.Sp, F.Land, F.Sp,
            Call("unionDeficit", family, F.D(4), F.D(1)), F.Sp, F.Land, F.Sp,
            Call("unionDeficit", family, F.D(3), F.D(3)));
        var result = F.Seq(F.Open, premises, F.Close, F.Sp, F.Implies, F.Sp, F.Open, witness, F.Close);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), F.Id("Nat"),
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("F"), Call("Family", n), result));
    }

    private static Formula Call(string name, params Formula[] values) =>
        new Formula.Apply(F.Id(name), [.. values]);
}
