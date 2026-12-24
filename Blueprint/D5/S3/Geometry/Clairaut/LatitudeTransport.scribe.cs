using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Clairaut;

internal sealed class LatitudeTransportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Matched latitude transport.",
        H("Matched latitude transport"),
        Blocks(Describe.Lean(
            DescribeId.Create("result"),
            DeclarationHandle.Create("D5/S3/Geometry/Clairaut/LatitudeTransport.warped_round_connector_cubic"),
            H("Matched latitude transport"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LieTheory/omegainstitute2026quantumgeometry")),
            Blocks(Paragraph(Text("The physical and round charts use the same starting latitude, signed latitude"
                + " span and mean azimuth slope. The two angular momenta are solved independently"
                + " on their regular branches. Integrating the sine-weighted difference removes"
                + " the common first two orders. The centered second moment of the unit interval"
                + " gives one twelfth of the product of the base weight derivative and the"
                + " difference of the latitude derivatives of the two azimuth rates. The cubic"
                + " coefficient remains nonzero off the waist when the squared physical meridional"
                + " fraction lies strictly between zero and one half and the calibrated angular"
                + " radius is at most one."))),
            DescribeRole.Theorem))));
}
