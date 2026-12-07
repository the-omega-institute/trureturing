using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class HaslegraveTreeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/EdgeLabeling/HaslegraveTree.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Paired grids give bipartite trees with bounded root walks and controlled edge labels.",
        H("A tree on two copies of a finite grid"),
        Blocks(
            Describe.Lean(DescribeId.Create("graph"),
                DeclarationHandle.Create(Prefix + "graph"),
                H("The paired-grid graph"),
                StatementSource.FromAuthor(Disp(Seq(Seq(Operatorname, Grp(F.Id("T"))), Open, F.Id("k"),
                    Comma, F.Id("r"), Comma, Ell, Sp, Close, Sp, Colon, Sp, Seq(Operatorname,
                    Grp(F.Id("SimpleGraph"))), Open, Seq(Operatorname, Grp(F.Id("Vertex"))), Open,
                    F.Id("k"), Comma, F.Id("r"), Comma, Ell, Sp, Close, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The vertex type has two copies A and B of the grid {0,…,r}^k and ℓ extra "
                    + "leaves. Join A(x) to B(x) at every grid point and B(x) to A(parent(x)) when x "
                    + "is nonzero. The parent decrements the first positive coordinate. Join each "
                    + "extra leaf to A(0)."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("istree"),
                DeclarationHandle.Create(Prefix + "isTree"),
                H("The paired grid is a tree"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, Sp, F.Id("k"), Comma, F.Id("r"), Comma,
                    Ell, Sp, Sp, InMacro, Sp, Sp, Seq(Mathbb, Grp(F.Id("N"))), Comma, Sp,
                    Seq(Operatorname, Grp(F.Id("Tree"))), Open, Seq(Operatorname, Grp(F.Id("T"))), Open,
                    F.Id("k"), Comma, F.Id("r"), Comma, Ell, Sp, Close, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The paired edges and the parent edges give a route to the root, since every "
                    + "parent step reduces the sum of coordinates. The graph has one fewer edge than "
                    + "vertices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("vertex-card"),
                DeclarationHandle.Create(Prefix + "vertex_card"),
                H("The number of vertices"),
                StatementSource.FromAuthor(Disp(Seq(Bar, Seq(Operatorname, Grp(F.Id("Vertex"))), Open,
                    F.Id("k"), Comma, F.Id("r"), Comma, Ell, Sp, Close, Bar, Sp, Eq, Sp, D(2), Times, Sp,
                    Open, F.Id("r"), Plus, D(1), Close, Sp, Caret, Grp(Seq(F.Id("k"))), Sp, Plus, Sp, Ell,
                    Sp))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each grid copy has (r+1)^k points. The extra leaves contribute ℓ further "
                    + "vertices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("root-walks"),
                DeclarationHandle.Create(Prefix + "root_walks"),
                H("A uniform root walk bound"),
                StatementSource.FromAuthor(Disp(Seq(Open, D(0), Lt, F.Id("k"), Sp, Land, Sp, Sp, D(0), Lt,
                    F.Id("r"), Close, Sp, Implies, Sp, Sp, Forall, Sp, Sp, F.Id("v"), Sp, InMacro, Sp, Sp,
                    Seq(Operatorname, Grp(F.Id("Vertex"))), Open, F.Id("k"), Comma, F.Id("r"), Comma, Ell,
                    Sp, Close, Comma, Sp, Exists, Sp, Sp, F.Id("p"), Sp, InMacro, Sp, Sp,
                    Seq(Operatorname, Grp(F.Id("Walks"))), Open, Seq(Operatorname, Grp(F.Id("root"))),
                    Comma, F.Id("v"), Close, Comma, Sp, Seq(Operatorname, Grp(F.Id("length"))), Open,
                    F.Id("p"), Close, Sp, Leq, Sp, Sp, D(2), Times, Sp, F.Id("k"), Times, Sp,
                    F.Id("r")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a vertex in the first copy, each step to its parent takes two edges. To "
                    + "reach the second copy, one can use the parent edge in the reverse direction "
                    + "for a nonzero point, and the matching edge at zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("walk-count-lt-vertex-card"),
                DeclarationHandle.Create(Prefix + "walk_count_lt_vertex_card"),
                H("The tree exceeds the order bound for k minus one differences"),
                StatementSource.FromAuthor(Disp(Seq(Open, D(0), Lt, F.Id("k"), Sp, Land, Sp, Sp, Open,
                    D(4), Times, Sp, F.Id("k"), Plus, D(1), Close, Caret, Grp(Seq(F.Id("k"), Minus,
                    D(1))), Leq, Sp, F.Id("r"), Close, Sp, Implies, Sp, Sp, Open, D(4), Times, Sp,
                    F.Id("k"), Times, Sp, F.Id("r"), Plus, D(1), Close, Caret, Grp(Seq(F.Id("k"), Minus,
                    D(1))), Sp, Lt, Sp, Bar, Seq(Operatorname, Grp(F.Id("Vertex"))), Open, F.Id("k"),
                    Comma, F.Id("r"), Comma, Ell, Sp, Close, Bar))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The base factor 4kr+1 is at most (4k+1)r once r is positive, and the threshold "
                    + "lets one absorb the factor (4k+1)^(k−1) into r. The two grid copies give the "
                    + "strict inequality."))), DescribeRole.Theorem))));
}
