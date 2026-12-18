using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Clairaut;

internal sealed class GaussPrefixConnectorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cubic spin correction from the Gauss marks.",
        H("Cubic spin correction from the Gauss marks"),
        Blocks(Describe.Lean(
            DescribeId.Create("result"),
            DeclarationHandle.Create("D5/S3/Geometry/Clairaut/GaussPrefixConnector.actual_gauss_prefix_connector"),
            H("Cubic spin correction from the Gauss marks"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LieTheory/omegainstitute2026quantumgeometry")),
            Blocks(Paragraph(Text("The latitude span and angular chord use the same two smooth prefix marks."
                + " Dividing the shorter angular arc by the latitude span yields a smooth common"
                + " input for the two Clairaut shooting equations. Their frame integral difference"
                + " is the cube of the scale times a smooth coefficient with a nonzero collapse"
                + " value. The transverse axis comes from the normalized angular cross product"
                + " in the starting normal frame, oriented from meridian to azimuth. The axis"
                + " is unit and imaginary at positive scales. The divided lift at collapse is this"
                + " axis times half the angle coefficient. The statement applies in the regular"
                + " oblique range and requires the given smoothly divided prefix marks. The common"
                + " matched terminal family is a separate geometric obligation."))),
            DescribeRole.Theorem))));
}
