using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS.Reflection;

internal sealed class HardCoreAmbiguityDimensionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/Reflection/HardCoreAmbiguityDimension";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A seven-dimensional ambiguity locus for adjacent pair observations",
        H("A seven-dimensional ambiguity locus for adjacent pair observations"),
        Blocks(
            Describe.Lean(DescribeId.Create("hardcoreambiguitydimension-exists-open-dimh-ambiguousprojectors-eq-seven"),
                DeclarationHandle.Create(Module + ".exists_open_dimH_ambiguousProjectors_eq_seven"),
                H("A seven-dimensional ambiguity locus for adjacent pair observations"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Geometry/critchmorton2014mps")),
                Blocks(Paragraph(Text("For every length at least seven, there is an ambient open neighborhood of the equal-weight cyclic independent-set projector. In every smaller witness neighborhood, the actual targets that admit a distinct actual periodic bond-two competitor with the same trace-one adjacent marginal have Hausdorff dimension exactly seven in the matrix entrywise norm. The lower bound uses the Lipschitz parameter decoder for the moving reflection plane. The upper bound uses the nonzero residual readout difference between the two analytic branches."))),
                DescribeRole.Theorem))));
}
