using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight;

internal sealed class PerturbationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/Perturbation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Suppose the initial residual cap is four, the horizontal cap is three, and the weighted transported predecessor average lies within distance two of the initial potential. The selected representative of each predecessor cohort carries the prescribed mass and gives a residual at most two.",
        H("Perturbation of a breadth-first potential"),
        Blocks(Describe.Lean(DescribeId.Create("main"),
            DeclarationHandle.Create(Module + ".exists_perturbed_potential"),
            H("The uniform perturbation estimate"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Move each potential toward the transported average by its path counter divided by twice 1+2B. The selected predecessor weight gives a credit that pays for the earlier endpoint’s shift plus the reciprocal gap."))), DescribeRole.Theorem))));
}
