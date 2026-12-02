using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Eulerian;

internal sealed class BipartiteArborescenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized inward-arborescence count of a labeled Eulerian complete bipartite orientation is a Gram determinant.",
        H("The normalized count at a fixed root"),
        Blocks(Describe.Lean(
            DescribeId.Create("bipartite-normalized-inward-count"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Graph/Eulerian/BipartiteArborescence.normalized_inward_count"),
            H("The count and the Gram determinant"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromLiterature(
                LibraryNoteRef.Create("D5/L/GraphInvariants/gilman2026arborescences")),
            Blocks(Paragraph(Text(
                "Let o be an Eulerian orientation of the labeled complete bipartite graph with "
                + "positive sizes n and m, and let v be any fixed vertex in either part. "
                + "A(o,v) counts spanning arborescences directed toward v. "
                + "B has entry +1 for a left-to-right arc and −1 for a right-to-left arc. "
                + "The equality is over the rationals. The directed all-minors matrix-tree theorem "
                + "gives the signed cofactor identity and the block determinant gives the displayed expression. "
                + "Gilman's Eq. (14) uses the half-sign matrix and a sum of squared minors. "
                + "[Eq. (14), p. 12](https://arxiv.org/pdf/2612.00800v1#page=12)"))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var n = F.Id("n");
        var m = F.Id("m");
        var b = F.Id("B");
        var o = F.Id("o");
        var v = F.Id("v");
        var left = Seq(Call("A", o, v), Sp,
            new Formula.Power(Paren(Fraction(Num(2), m)), Seq(n, Minus, Num(1))), Sp,
            new Formula.Power(Paren(Fraction(Num(2), n)), Seq(m, Minus, Num(1))));
        var transpose = new Formula.Power(b, F.Id("T"));
        var gram = Seq(F.Id("I"), Sp, Plus, Sp, Fraction(Num(1), Seq(n, m)), Sp, transpose, b);
        return Disp(new Formula.Relation(left, FormulaRelationOperator.Equal,
            Fraction(Call("det", gram), Num(2))));
    }

    private static Formula Fraction(Formula top, Formula bottom) => Seq(Frac, Grp(top), Grp(bottom));

    private static Formula Paren(Formula body) => Seq(Open, body, Close);
}
