using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CycleSystems;

internal sealed class CorryCycleSystemsWindmillDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Choices of earlier blades give distinct unordered cycle systems.",
        H("Cycle systems of triangular windmills"),
        Blocks(
            Paragraph(Text("Use the triangular windmill graph from WindmillClassification on the literal carrier Option (Fin r × Fin 2), with none as the hub and some (i, j) as blade tips. Its r blades are edge-disjoint triangles sharing one hub, giving 2r + 1 vertices, 3r edges and corank r.")),
            Paragraph(Text("The member indexed by a blade contains that blade and an arbitrary subset of earlier blades. In any nonempty selected subfamily the largest selected blade index gives a full circuit in the unique union. The largest blade in each member identifies its index, so every choice is recovered from the unordered family. The component augmentation of Theorem 3.13 motivates this construction, and the unique-union check follows directly from the blade ordering."))),
        []));
}
