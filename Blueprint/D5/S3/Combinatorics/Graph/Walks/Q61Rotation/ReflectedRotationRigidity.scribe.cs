using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.Q61Rotation;

internal sealed class Q61ReflectedRotationRigidityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61Rotation/ReflectedRotationRigidity";
    private const string Digest = "A half-Lipschitz Bellman potential has a common slope in irrational rotation charts.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Dynamics.Ergodic.AddCircleAdd")),
        H("Bellman rigidity under a reflected rotation conjugacy"),
        Blocks(
            Paragraph(Text("Each open chart lifts a circle arc and maps it isometrically to physical coordinates. The physical map may preserve or reverse orientation. https://github.com/the-omega-institute/trureturing-source-theories/pull/65")),
            Describe.Lean(
                DescribeId.Create("reflected-rotation-rigidity"),
                DeclarationHandle.Create(Module + ".reflected_rotation_rigidity"),
                H("The slope is constant in the lifted charts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On regular steps the Bellman equality implies an almost-everywhere invariant derivative under the infinite-order rotation. Ergodicity makes the derivative constant. Absolute continuity recovers affine restrictions, with common slope of absolute value at most one half and a separate intercept in each chart."))),
                DescribeRole.Theorem))));
}
