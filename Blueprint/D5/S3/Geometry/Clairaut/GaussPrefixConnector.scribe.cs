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
            Blocks(
                Paragraph(Text("Take a positive integer n. Near the zero-scale base the two angular"
                    + " marks are pure imaginary unit quaternions. Latitude and angular differences"
                    + " are the scale times their divided profiles, both nonzero at the base."
                    + " The initial latitude, initial angular mark and both divided profiles are"
                    + " jointly C^n there. At the limiting latitude a, require b positive,"
                    + " f = b cos(a) minus one half positive, sin(a) nonzero and b cos(a) at most one."
                    + " The squared limiting divided angular norm over the squared limiting"
                    + " divided latitude span exceeds (b/f) squared.")),
                Paragraph(Text("At nearby positive scales the two shooting integrals equal the shorter"
                    + " angular arc, twice arcsine of half the angular chord norm. Their"
                    + " sine-weighted difference, physical minus round, is the cube of the scale"
                    + " times a jointly C^n coefficient with nonzero collapse value. The jointly"
                    + " C^n directed axis is minus star(N₀) times the normalized ordered angular"
                    + " cross product, where N₀ is the starting Gauss normal. This axis is unit"
                    + " and imaginary at positive scales. The corresponding signed half-angle"
                    + " lift is one plus the cube of the scale times a jointly C^n quaternion."
                    + " At collapse that quaternion is half the angle coefficient times the"
                    + " limiting axis. The common terminal-matched family is a separate obligation."))),
            DescribeRole.Theorem))));
}
