using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.CoveringProperties;

internal sealed class StaynovaQuasiLindelofProductDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/CoveringProperties/StaynovaQuasiLindelofProduct";
    private static readonly LibraryNoteRef Staynova =
        LibraryNoteRef.Create("D5/L/Topology/staynova2012quasilindelof");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The product of the unit interval with any Hausdorff quasi-Lindelöf space is quasi-Lindelöf.",
        H("Quasi-Lindelöfness of the unit-interval product"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quasi-lindelof-covering-property"),
                DeclarationHandle.Create(Module + ".IsQuasiLindelof"),
                H("The quasi-Lindelöf covering property"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Staynova),
                Blocks(Paragraph(Text(
                    "For every closed subset F and every cover of F by ambient open sets, "
                    + "a countable subfamily has union whose ambient closure contains F."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("staynova-unit-interval-product"),
                DeclarationHandle.Create(Module + ".staynova_unitInterval_prod"),
                H("The interval product is quasi-Lindelöf"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Staynova),
                Blocks(
                    Paragraph(Text(
                        "For every Hausdorff quasi-Lindelöf space X, the product of the real closed "
                        + "unit interval and X in that order, with the product topology, is "
                        + "quasi-Lindelöf. This answers the second question after Proposition 1.12.")),
                    Paragraph(Text(
                        "In a compact regular second-countable space, the closures of a countable "
                        + "base form a compact network. Each point of an open neighborhood lies in "
                        + "a base element whose closure is contained in that neighborhood. This "
                        + "applies to the unit interval.")),
                    Paragraph(Text(
                        "With the compact-network space in the second coordinate, restrict a closed "
                        + "set to each compact slice and project onto X. Each projection is closed. "
                        + "The horizontal sections of the original open cover at heights in the slice "
                        + "cover that projection. Apply quasi-Lindelöfness in X and choose one "
                        + "representative height and original cover member for each selected section.")),
                    Paragraph(Text(
                        "The original cover members selected over all slices are countable. For a "
                        + "product neighborhood of a point of the closed set, choose a compact network "
                        + "member containing its height and contained in the vertical neighborhood. "
                        + "The corresponding horizontal closure condition gives a selected section "
                        + "meeting the horizontal neighborhood. Its representative height places the "
                        + "intersection point in the product neighborhood and in the selected union. "
                        + "The coordinate-swap homeomorphism gives the source order."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("staynova-2012-unit-interval-quasi-lindelof-product"),
                    ResolutionKind.Proved)))));
}
