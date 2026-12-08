using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingReadoutCalibrationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cross-axis Pauli readouts control total variation at common row, column and XOR distributions.",
        H("Sharp calibration of Pauli readouts"),
        Blocks(
            Describe.Lean(DescribeId.Create("pauli-readout-calibration"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.fixed_readout_sharp"),
                H("Sharp variation bound at equal marginal and XOR distributions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Two normalized nonnegative tables have the same row, column and XOR distributions. "
                    + "If each of their six cross-axis readouts differs by at most a nonnegative delta, "
                    + "their total variation is at most the smaller of 1 and nine eighths of delta. "
                    + "Fourier inversion expresses the table difference in the six remaining characters. "
                    + "The sum of absolute cell values is convex in the six differences. At the 64 corners "
                    + "of the unit cube its maximum is 36 before dividing by 32. "
                    + "The upper bound is attained at every delta. Both witnesses can have row, column "
                    + "and XOR weights (3, 2, 2, 2)/9. Two disjoint tables in this family have variation 1 "
                    + "and a gap of eight ninths in each cross-axis readout. Interpolation gives every smaller value."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pauli-cyclic-exact-readout"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.cyclic_exact_readout_sharp"),
                H("Sharp ambiguity for an exact three-readout cycle"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Choose the three cross-axis correlations from either directed cycle of Pauli axes. "
                    + "Two normalized tables agree on these correlations and share their row, column and XOR "
                    + "distributions. If the combined fourth-label marginal mass is at most eta, the greatest "
                    + "possible variation is the smaller of 1 and twice eta. At fixed marginals the "
                    + "variation is at most four times the smaller individual fourth-label marginal. "
                    + "Either side having zero fourth-label weight therefore forces the two tables to coincide. "
                    + "Each cycle leaves three "
                    + "Fourier coefficients. Their distinct axes make each row and column of the table "
                    + "difference a permutation of the fourth row. A single remaining character yields an "
                    + "attaining difference after scaling its positive and negative parts. Its combined "
                    + "fourth-label marginal mass is half the attained variation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pauli-two-readout-obstruction"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.two_exact_readouts_obstruction"),
                H("A variation witness for any pair of exact readouts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For any two selected cross-axis correlations there are tables agreeing on both and "
                    + "sharing row, column and XOR distributions, with fourth-label marginal mass at most "
                    + "eta and variation equal to the smaller of 1 and four times eta. Two unmeasured "
                    + "characters share an axis. Choosing their relative sign cancels the difference on "
                    + "one fourth-label slice and leaves a signed pair with the required variation. The "
                    + "witness uses combined fourth-label mass equal to a quarter of that variation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pauli-fixed-law-cyclic-diameter"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.cyclic_exact_fixed_law_diameter"),
                H("Exact cyclic-readout diameter at fixed distributions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix feasible row, column and XOR laws. Choose either directed cycle of Pauli axes "
                        + "and require the two tables to agree on its three cross-axis readouts. Their common "
                        + "readout values may vary when maximizing total variation. The maximum is four "
                        + "times the least of 24 probabilities, and some pair attains it. Take the four "
                        + "single-label probabilities in each of the three laws, then take the four joint "
                        + "binary probabilities for each of the three nonidentity labels k. In the cut for k, "
                        + "each axis is split into the pair {0, k} and its complement. If s, t and u are the "
                        + "respective masses outside that pair in the row, column and XOR laws, the four "
                        + "joint probabilities are (2 − s − t − u)/2, (s − t + u)/2, "
                        + "(−s + t + u)/2 and (s + t − u)/2.")),
                    Paragraph(Text(
                        "For a difference of total variation T, its positive and negative parts each "
                        + "have mass T/4 in every row, column and XOR diagonal. Removing these parts from "
                        + "the two tables leaves a common nonnegative table whose single-label and binary "
                        + "cut masses have each dropped by T/4. Conversely, when all these residual masses "
                        + "are nonnegative, the three-cut feasibility theorem gives a common table after "
                        + "normalization. The zero-mass residual uses the zero table. Add the two signed "
                        + "parts of a suitably scaled unmeasured character to reach the claimed maximum.")),
                    Paragraph(Text(
                        "For example, distribute 3/5 of the mass uniformly over the twelve entries "
                        + "outside one binary cut cell and 2/5 uniformly over all sixteen entries. Every "
                        + "single-label probability is at least 1/5, and the chosen cut cell has "
                        + "probability 1/10. The other cut cells have probabilities at least 1/10, so the "
                        + "maximum variation is 2/5."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pauli-readout-difference"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.coefficient_sub"),
                H("The coefficient of a table difference"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Subtract the two table coefficients to get the coefficient of the table difference. "
                    + "This lets equal readouts become zero constraints on a signed table."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pauli-cyclic-readout-kernel"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.cyclic_readout_kernel_iff"),
                H("The nullspace of the prescribed cyclic measurements"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A signed table has zero row, column, XOR and selected cyclic coefficients exactly "
                    + "when it is constant on each of the four unmeasured-character blocks and the "
                    + "sum of those four constants is zero. This identifies every displacement in a "
                    + "fixed-record fiber."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pauli-four-label-xor-table"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.xor_table"),
                H("XOR addition on the four Pauli labels"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The four-by-four lookup table agrees with bitwise XOR for every pair of labels. "
                    + "The signed cycle reconstruction uses this identity for the XOR sums of its cells."))),
                DescribeRole.Theorem)),
        []));
}
