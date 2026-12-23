using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SetFamilies;

internal sealed class ThreeWiseDegreeDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Combinatorics/SetFamilies/ThreeWiseDegree";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A minimum-degree bound for three-wise union families on nonempty ground sets.",
        H("The three-wise union degree bound"), Blocks(
            Paragraph(Text(
                "The degree of a point counts the members of the family that contain it. "
                + "The union of any three members, allowing repetitions, must omit some point.")),
            Describe.Lean(DescribeId.Create("three-wise-union-minimum-degree"),
                DeclarationHandle.Create(Gid + ".three_wise_minimum_degree"),
                H("Minimum degree"), StatementSource.FromAuthor(F.Disp(Statement())),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create(
                    "D5/L/SetFamilies/franklwang2026fourwiseunion")),
                Blocks(
                    Paragraph(Text(
                        "If the family omits a point, its degree is zero. Otherwise take the downward "
                        + "closure and apply the size bound for three-wise union downsets. "
                        + "A four-point hole yields a point of degree at most 2^(n-4).")),
                    Paragraph(Text(
                        "In the remaining case the family has density at most 9/32. "
                        + "The cubic Walsh moment and Parseval's identity yield the 63/736 bound. "
                        + "The point has at most that degree in the original family."))),
                DescribeRole.Theorem)), []));

    private static Formula Statement()
    {
        var n = F.Id("n");
        var family = F.Id("F");
        var x = F.Id("x");
        var degree = F.Seq(new Formula.Number(736), F.Sp, F.Cdot, F.Sp, Call("degree", family, x));
        var upper = F.Seq(new Formula.Number(63), F.Sp, F.Cdot, F.Sp, new Formula.Power(F.D(2), n));
        var witness = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("x"),
            Call("Fin", n), F.Seq(degree, F.Sp, F.Le, F.Sp, upper));
        var premises = F.Seq(F.D(1), F.Sp, F.Le, F.Sp, n, F.Sp, F.Land, F.Sp,
            Call("unionDeficit", family, F.D(3), F.D(1)));
        var result = F.Seq(F.Open, premises, F.Close, F.Sp, F.Implies, F.Sp, F.Open, witness, F.Close);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), F.Id("Nat"),
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("F"), Call("Family", n), result));
    }

    private static Formula Call(string name, params Formula[] values) =>
        new Formula.Apply(F.Id(name), [.. values]);
}
