using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.SubdivisionCarriers;

internal sealed class SelectorCarrierNormalFormDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/SubdivisionCarriers/SelectorCarrierNormalForm";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Terminal contractions for accelerated selector carriers",
        H("Terminal contractions for accelerated selector carriers"),
        Blocks(
            Theorem("selector-subdivision-contiguity", "selector_compares_to_subdivision",
                "A face-member choice compares with a subdivided choice",
                "On each flag, the chosen vertex images lie in its greatest face. "
                + "Use a comparable order-map fence to pass from the image of the flag "
                + "to that greatest face, which is directly contiguous to the selector."),
            Theorem("selector-iterated-comparison", "selector_compares_to_iterate",
                "Selector comparison iterates",
                "Lift the preceding contiguity chain and compare the next face-member choice "
                + "to the subdivided choice."),
            Theorem("accelerated-carrier-normal-form", "accelerated_carrier_normal_form",
                "Accelerated carriers compare with a subdivided composite of selectors",
                "After m rounds, the domain has 4m subdivisions and the parameter has 3m. "
                + "Compare the carrier with the 3m-fold subdivision of a composite of m "
                + "face-member selectors, after the equality of the subdivision depths."),
            Theorem("accelerated-carrier-fixed-target-transport", "contraction_of_accelerated_carrier",
                "A fixed-target contraction passes through the accelerated carrier",
                "Subdivide the contiguity chain for the composed selector and postcompose "
                + "the normal-form comparison with the subdivided ambient map."),
            Theorem("accelerated-carrier-eventual-termination", "eventually_contracts_accelerated_carrier",
                "A nullhomotopic realization contracts at every sufficiently late round",
                "For a simplicial map between finite complexes with nullhomotopic realization, "
                + "fixed-target simplicial approximation gives a common threshold and "
                + "constant vertex. The composed selectors satisfy its original-support "
                + "hypothesis. The carrier comparison transports the contraction "
                + "in any finite dimension."),
            Theorem("terminal-carrier-comparison", "contraction_of_selector_normal_form",
                "A carrier comparison suffices for synchronous contraction",
                "If a carrier is contiguous to the simultaneous subdivision of the "
                + "chosen source map, lift its fixed-target contraction and concatenate "
                + "the comparison in the subdivided ambient."))));

    private static DocumentBlock Theorem(string id, string declaration,
        string title, string explanation) => Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026stablecategorysubdivisioncarriers")),
            Blocks(Paragraph(Text(explanation))),
            DescribeRole.Theorem);
}
