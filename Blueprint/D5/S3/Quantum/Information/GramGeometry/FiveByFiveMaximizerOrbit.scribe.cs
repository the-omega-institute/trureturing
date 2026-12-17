using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class FiveByFiveMaximizerOrbitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Real five-by-five flat-product purity maximizers form one local rotation orbit.",
        H("The orbit of the five-by-five maximizers"),
        Blocks(Describe.Lean(
            DescribeId.Create("single-special-orthogonal-orbit"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Information/GramGeometry/FiveByFiveMaximizerOrbit.maximal_flat_purity_same_special_orthogonal_orbit"),
            H("Every two maximizing states are related by local rotations"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let B and C be real positive semidefinite matrices on the product of " +
                    "two real five-dimensional spaces. Assume both give the flat quadratic " +
                    "readings on every real product vector and both have purity 89/625. " +
                    "There are two determinant-one orthogonal transformations, one for " +
                    "each input factor, whose Kronecker product conjugates C to B.")),
                Paragraph(Text(
                    "The equality spectrum gives an eigenvalue-five anchor for each raw " +
                    "Gram. Their resulting four-forms have normals of the same length. " +
                    "A local rotation matches the normals and hence the four-form pairings. " +
                    "The pairing identity extends to the full matrices by product basis " +
                    "vectors. In odd dimension the sign of one factor can be changed " +
                    "without changing conjugation, so both factors can have determinant one."))),
            DescribeRole.Theorem))));
}
