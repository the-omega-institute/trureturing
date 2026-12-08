using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingCycleFiberDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed classical Pauli readout record determines the shape and diameter of the joint-table fiber.",
        H("The joint tables of one cyclic readout record"),
        Blocks(
            Describe.Lean(DescribeId.Create("pauli-cyclic-record-simplex-diameter"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCycleFiber.cyclic_at_record_simplex_diameter"),
                H("The simplex and sharp total variation diameter at a prescribed record"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Prescribe both marginals, the XOR law and the three cross-axis readouts from "
                        + "one directed cycle. Take any nonnegative normalized table realizing the record. "
                        + "The three unmeasured characters divide its cells into four blocks of four. "
                        + "Subtract the minimum from each of the four entries in its block. The resulting "
                        + "residual table and the sum of the four minima are intrinsic to the record.")),
                    Paragraph(Text(
                        "Each table with the same record is given by a unique nonnegative vector of four "
                        + "offsets with sum equal to the sum of minima. Add each offset to the corresponding "
                        + "block. This parametrizes a translated simplex, which is a single table when "
                        + "the sum is zero. The greatest total variation is four times the sum of minima, "
                        + "attained by putting the entire offset in two different blocks in the two tables.")),
                    Paragraph(Text(
                        "The marginal, XOR and chosen readout constraints leave only the span of the "
                        + "three unmeasured Klein characters. Their joint sign patterns give the four "
                        + "blocks. A table difference is constant on every block and has zero total "
                        + "offset. Nonnegativity in each block then depends only on its least entry. "
                        + "Every offset is repeated four times, which gives the factor four in total variation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pauli-cyclic-record-compatibility"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCycleFiber.cyclic_record_compatibility"),
                H("Compatibility and sharp diameter from the recorded values"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Each of the row, column and XOR distributions has total mass one. Add their "
                        + "three contributions at a cell, divide by four and subtract one eighth. "
                        + "Add the three observed product characters weighted by their readings and "
                        + "divided by sixteen. The signed table then has the prescribed laws and readings. "
                        + "Its three unmeasured cross-axis character coefficients are zero.")),
                    Paragraph(Text(
                        "Sum the smallest signed entry from each of the four hidden-character blocks. "
                        + "The record is compatible exactly when this sum is nonnegative. Every "
                        + "compatible table is normalized, and four times the sum is their attained "
                        + "total variation diameter.")),
                    Paragraph(Text(
                        "Each table with the given measurements differs from the signed table by "
                        + "one constant per block, with the four constants adding to zero. To make "
                        + "the entries nonnegative, each constant must be at least the negative of "
                        + "its block minimum. The four inequalities admit such a zero-sum correction "
                        + "exactly when the block minima have nonnegative sum."))),
                DescribeRole.Theorem)),
        []));
}
