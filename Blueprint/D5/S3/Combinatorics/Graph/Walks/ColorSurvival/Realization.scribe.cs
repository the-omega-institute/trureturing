using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.ColorSurvival;

internal sealed class ColorSurvivalRealizationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reciprocal integer stub counts admit a finite simple regular realization.",
        H("Simple regular graphs from profiles"),
        Blocks(Describe.Lean(
            DescribeId.Create("color-survival-integer-profile-realization"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Graph/Walks/ColorSurvival/Realization.integer_profile_realization"),
            H("Realizing integer profiles"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Let the type and profile sets be finite. Each profile has a base type, a natural "
                + "multiplicity and a natural neighbor count for each type. Assume positive degree, "
                + "at least one positive multiplicity, total neighbor count d at each profile, and "
                + "equal total stubs in the two directions for every pair of base types. "
                + "The realization is a nonempty finite simple d-regular graph. Every "
                + "vertex has its prescribed neighbor counts and the number of vertices in any "
                + "collection of profiles is 2d times the sum of their multiplicities. "
                + "Two sheets accommodate stubs within a type, and distinct cyclic offsets separate "
                + "parallel edges while preserving incident edges at every lifted vertex."))),
            DescribeRole.Theorem))));
}
