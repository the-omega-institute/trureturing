using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.TernaryKernel;

internal sealed class TernaryKernelExactCoverDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/TernaryKernel/ExactCover.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact Cover determines whether the incidence graph has ternary kernel defect zero or one.",
        H("An Exact Cover reduction for ternary adjacency kernels"),
        Blocks(
            Paragraph(Text(
                "For a finite Boolean incidence matrix M, Exact Cover asks for a zero-one vector x "
                + "with Mx equal to the all-ones vector. The reduction uses equations t+s=0, "
                + "x_i+y_i+s=0, (Mx)_j+u_j+s=0, u_j+v_j+s=0 and u_j+w_j+t=0. "
                + "Let B be their zero-one coefficient matrix. The graph has one vertex for each "
                + "equation and variable, and an edge for each coefficient one. Write G for this graph, "
                + "A for its real adjacency matrix, E for the equation vertices, and V for the "
                + "variable vertices.")),
            Describe.Lean(DescribeId.Create("reduction-graph-connected-bipartite"),
                DeclarationHandle.Create(Prefix + "graph_connected_bipartite"),
                H("The incidence graph is connected and bipartite"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Id("Connected"), F.Open, F.Id("G"), F.Close, F.Sp, F.Land, F.Sp, F.Id("BipartiteWith"), F.Open, F.Id("G"), F.Comma, F.Id("E"), F.Comma, F.Id("V"), F.Close))), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The two vertex types form the bipartition. Each row meets s or t, which are "
                    + "joined through the balance row. Every variable appears in a row. Both index "
                    + "types may be empty."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exact-cover-equivalence"),
                DeclarationHandle.Create(Prefix + "hasTernaryBasis_iff_exactCover"),
                H("Exact Cover and the ternary basis property"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Id("TernaryBasis"), F.Open, F.Id("A"), F.Close, F.Sp, F.Iff, F.Sp, F.Id("ExactCover"), F.Open, F.Id("M"), F.Close))), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The pivot equations make B surjective. The transpose thus has zero kernel, "
                    + "so the adjacency kernel is zero on the equation side and is ker B on the "
                    + "variable side. It is freely parametrized by t and x. With t=0, each "
                    + "coordinate unit vector for x has a ternary lift, since its image under M "
                    + "is a zero-one column. These lifts span the entire hyperplane t=0. Any "
                    + "ternary kernel vector outside that hyperplane can be signed so that t=1. "
                    + "The choice equations force x to be zero-one, and the upper and lower "
                    + "equations force u=0, giving Mx=1. A cover supplies a ternary lift with "
                    + "t=1, which spans the remaining direction together with the hyperplane."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exact-cover-defect"),
                DeclarationHandle.Create(Prefix + "defect_eq"),
                H("The defect is zero or one"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Open, F.Id("ExactCover"), F.Open, F.Id("M"), F.Close, F.Sp, F.Implies, F.Sp, F.Delta, F.Open, F.Id("A"), F.Close, F.Eq, F.D(0), F.Close, F.Sp, F.Land, F.Sp, F.Open, F.Neg, F.Sp, F.Id("ExactCover"), F.Open, F.Id("M"), F.Close, F.Sp, F.Implies, F.Sp, F.Delta, F.Open, F.Id("A"), F.Close, F.Eq, F.D(1), F.Close))), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The defect subtracts the dimension of the ternary span from the kernel "
                    + "dimension. With a cover this span fills the kernel. Without a cover it is "
                    + "the kernel of the surjective functional extracting t, so its codimension "
                    + "is one."))), DescribeRole.Theorem))));
}
