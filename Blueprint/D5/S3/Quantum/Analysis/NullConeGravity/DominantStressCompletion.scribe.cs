using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class DominantStressCompletionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The half difference gives the sharp shared density for two symmetric stress branches with zero energy current.",
        H("Common positive density for a prescribed stress difference"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("common-density-for-zero-current-stresses"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/DominantStressCompletion.common_density_iff"),
                H("Sharp density for two future-cone preserving stresses"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A stress with zero energy current preserves the future cone when its density is nonnegative and its spatial action has Euclidean operator norm at most that density. The proof tests each spatial velocity by adjoining its length as the time component of a null vector.")),
                    Paragraph(Text("The norm of the difference of two such actions is at most twice the common density. Taking half the prescribed difference and its negative realizes the bound.")),
                    Paragraph(Text("The independent replay uses the criterion pointwise for a trace-free conserved shear on flat spacetime. A compact spatial density shared by both branches cancels in their linearized tidal contrast. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/1880"))),
                DescribeRole.Theorem)), []));
}
