using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class SpnMinorClosureDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/SpnMinorClosure";
    private const string Digest = "Establish SPN graph minor closure through finite connected branch sets and elementary graph operations.";
    private static readonly LibraryNoteRef HogbenShakedMonderer =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/hogbenshakedmonderer2019spngraphs");
    private static readonly LibraryNoteRef ShakedMonderer =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/shakedmonderer2016spngraphs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Minor closure of finite SPN graphs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spn-graph-minor-model"),
                DeclarationHandle.Create(Module + ".IsGraphMinor"),
                H("Connected branch sets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A minor model labels each original vertex by either a target vertex or no label. Every target vertex has a nonempty branch set. Every pair in a branch set is joined by a finite original walk contained in that set. Each target adjacency has an original edge between its two branch sets. The partial labeling makes the branch sets disjoint."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("spn-graph-minor-operation-equivalence"),
                DeclarationHandle.Create(Module + ".isGraphMinor_iff_operations"),
                H("Equivalence with finite graph operations"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In a model with a nonsingleton branch set, choose an internal edge and contract it by the native simple graph map. The labels descend to the quotient because the two endpoints have the same label. In the image of a branch walk, omit steps whose endpoint images coincide. Each target edge still has an incident-edge witness. The vertex cardinality decreases. Once every branch set is a singleton, delete the unused vertices and excess edges and relabel.")),
                    Paragraph(Text("In reverse, vertex and edge deletion and relabeling have singleton branch models. A single-edge contraction has one two-vertex connected branch set and all other branch sets are singletons. Composition lifts each intermediate branch walk using its original connected branch sets and edge witnesses. Induction over the operations therefore gives a branch-set model."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spn-graph-minor-closed"),
                DeclarationHandle.Create(Module + ".minor_closed"),
                H("Every finite graph minor of an SPN graph is SPN"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(HogbenShakedMonderer, ShakedMonderer),
                Blocks(
                    Paragraph(Text("For vertex deletion, extend a real copositive matrix by zero rows and columns using a rectangular nonnegative congruence. Restrict the resulting SPN decomposition to the retained vertices. Edge deletion and vertex relabeling use the support and equivalence lemmas. The edge-contraction theorem supplies the remaining elementary operation. The finite operation characterization and induction give the result for every ordinary graph minor.")),
                    Paragraph(Text("This proves the finite-graph assertion of Conjecture 5.4 on p. 385. Lemma 4.2 of the 2016 paper gives the subgraph property. Graph edges can have zero matrix entries, and both summands of an SPN decomposition have unrestricted graph support. The support-equivalence theorem transfers the result to exact matrix realization."))),
                DescribeRole.Theorem))));
}
