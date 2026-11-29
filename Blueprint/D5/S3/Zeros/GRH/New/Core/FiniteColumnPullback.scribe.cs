using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.GRH.New.Core;

internal sealed class FiniteColumnPullbackDocument : IScribeDocumentDefinition
{
    private static Formula Op(string name, params Formula[] args) =>
        Seq(Operatorname, Grp(F.Id(name)), Open,
            Seq(args.SelectMany((arg, i) => i == 0 ? new[] { arg } : new[] { Comma, arg }).ToArray()),
            Close);

    private static Formula Statement()
    {
        var ring = F.Id("O");
        var rows = F.Id("n");
        var cols = F.Id("k");
        var family = F.Id("F");
        var lattice = F.Id("Q");
        var selection = F.Id("s");
        var coordinates = F.Id("W");
        var pullback = F.Id("P");
        var minor = F.Id("H");
        var unit = F.Id("u");
        var x = F.Id("x");
        var y = F.Id("y");
        var combined = Op("Sum", cols, rows);
        var concatenated = Seq(OpenBracket, family, Bar, lattice, CloseBracket);
        return new Formula.Aligned([
            Seq(Forall, Sp, ring, Colon, F.Id("ValuationDomain"), Comma,
                rows, Comma, cols, Colon, F.Id("FiniteType"), Comma),
            Seq(Forall, Sp, family, Colon, Op("Mat", ring, rows, cols), Comma,
                lattice, Colon, Op("Mat", ring, rows, rows), Comma,
                Op("det", lattice), Neq, Sp, D(0), Implies),
            Seq(Exists, Sp, selection, Colon, Op("Embedding", rows, combined), Comma,
                coordinates, Colon, Op("Mat", ring, rows, combined), Comma,
                pullback, Colon, Op("Mat", ring, cols, cols), Comma,
                minor, Colon, Op("Mat", ring, rows, rows), Comma),
            Seq(minor, Eq, Op("minor", concatenated, selection), Land, Sp,
                Op("det", minor), Neq, Sp, D(0), Land, Sp,
                concatenated, Eq, minor, coordinates),
            Seq(Land, Sp, Op("im", pullback), Eq, OpenBrace,
                x, InMacro, Sp, ring, Caret, Grp(cols), Mid, Sp,
                Exists, Sp, y, InMacro, Sp, ring, Caret, Grp(rows), Comma,
                family, x, Eq, lattice, y, CloseBrace),
            Seq(Land, Sp, Exists, Sp, unit, InMacro, Sp, ring, Caret, Grp(Times), Comma,
                Op("det", lattice), Eq, unit, Op("det", pullback), Op("det", minor))
        ]);
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact pullback of a finite column lattice",
        H("Exact pullback of a finite column lattice"),
        Blocks(Describe.Lean(
            DescribeId.Create("finite-column-lattice-pullback"),
            DeclarationHandle.Create(
                "D5/S3/Zeros/GRH/New/Core/FiniteColumnPullback.exists_finite_column_pullback"),
            H("Exact image and determinant of the pullback"),
            StatementSource.FromAuthor(Disp(Statement())), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "The selected full minor uses the columns in the order given by the embedding. "
                + "Its columns generate the concatenation over the valuation domain. Moving those "
                + "columns to the end exposes a lower block that a unitriangular shear eliminates. "
                + "The determinant of the resulting block triangular matrix gives the identity up "
                + "to the sign of the column permutation. Applying the inverse shear to a lift "
                + "of a vector in the pullback gives zero in the last block by injectivity of "
                + "the selected minor. Conversely, a vector supported in the first block maps "
                + "to the pullback because the lower-left block vanishes."))),
            DescribeRole.Theorem))));
}
