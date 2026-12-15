using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SetFamilies;

internal sealed class FourWiseMinimumDegreeDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Combinatorics/SetFamilies/FourWiseMinimumDegree";
    private const string Bibliography = "D5/L/SetFamilies/franklwang2026fourwiseunion";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp four-wise union minimum degree and its equality families.",
        H("Minimum degree of four-wise union families"), Blocks(
            Paragraph(Text(
                "Let the ground set have n points, with n positive. The union of any four family "
                + "members, with repetitions allowed, omits a point. The degree of a point counts "
                + "the members that contain it.")),
            Describe.Lean(DescribeId.Create("four-wise-union-minimum-degree"),
                DeclarationHandle.Create(Gid + ".four_wise_minimum_degree"),
                H("Sharp bound"), StatementSource.FromAuthor(F.Disp(Statement(equality: false))),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create(Bibliography)),
                Blocks(Paragraph(Text(
                    "The downward closure preserves the union condition and can only increase degrees. "
                    + "If the minimum degree reaches the threshold, the closure covers the ground set. "
                    + "The strict triple-deficit bounds exclude both strict cases and force a three-point hole."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("four-wise-union-equality-families"),
                DeclarationHandle.Create(Gid + ".four_wise_equality"),
                H("All equality families"), StatementSource.FromAuthor(F.Disp(Statement(equality: true))),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create(Bibliography)),
                Blocks(
                    Paragraph(Text(
                        "In the hole case the downward closure is the Brace–Daykin family on five fixed points. "
                        + "Each of those points must retain its full link in the original family. "
                        + "This forces every member meeting the five-point set exactly once to be present.")),
                    Paragraph(Text(
                        "Members disjoint from the five points can be chosen freely. "
                        + "The forced members give each fixed point degree 2^(n-5). "
                        + "A point outside the block lies in five disjoint such links and has at least that degree."))),
                DescribeRole.Theorem)), []));

    private static Formula Statement(bool equality)
    {
        var n = F.Id("n");
        var family = F.Id("F");
        var point = F.Id("x");
        var scale = new Formula.Power(F.D(2), n);
        var scaledDegree = F.Seq(new Formula.Number(32), F.Sp, F.Cdot, F.Sp, Call("degree", family, point));
        var premises = F.Seq(F.D(1), F.Sp, F.Le, F.Sp, n, F.Sp, F.Land, F.Sp,
            Call("unionDeficit", family, F.D(4), F.D(1)));
        var bound = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("x"), Call("Fin", n),
            F.Seq(scaledDegree, F.Sp, F.Le, F.Sp, scale));
        var lower = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("x"), Call("Fin", n),
            F.Seq(scale, F.Sp, F.Le, F.Sp, scaledDegree));
        var result = equality ? F.Seq(F.Open, lower, F.Close, F.Sp, F.Iff, F.Sp, F.Open,
            Extremal(n, family), F.Close) : bound;
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), F.Id("Nat"),
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("F"), Call("Family", n),
                F.Seq(F.Open, premises, F.Close, F.Sp, F.Implies, F.Sp, F.Open, result, F.Close)));
    }

    private static Formula Extremal(Formula n, Formula family)
    {
        var block = F.Id("Z");
        var member = F.Id("A");
        var trace = Call("intersect", member, block);
        var forced = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("A"),
            Call("SubsetOfFin", n), F.Seq(F.Lvert, F.Sp, trace, F.Sp, F.Rvert, F.Sp, F.Eq, F.Sp,
                F.D(1), F.Sp, F.Implies, F.Sp, member, F.Sp, F.InMacro, F.Sp, family));
        var law = F.Seq(F.Lvert, F.Sp, block, F.Sp, F.Rvert, F.Sp, F.Eq, F.Sp, F.D(5), F.Sp,
            F.Land, F.Sp, family, F.Sp, F.Subseteq, F.Sp, Call("braceDaykin", block),
            F.Sp, F.Land, F.Sp, F.Open, forced, F.Close);
        return new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("Z"), Call("SubsetOfFin", n), law);
    }

    private static Formula Call(string name, params Formula[] values) =>
        new Formula.Apply(F.Id(name), [.. values]);
}
