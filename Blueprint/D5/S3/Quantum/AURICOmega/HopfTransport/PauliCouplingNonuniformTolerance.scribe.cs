using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingNonuniformToleranceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least common tolerance for a cyclic Pauli record with fixed feasible calibration laws.",
        H("Sharp tolerance at nonuniform calibration"),
        Blocks(
            Describe.Lean(DescribeId.Create("pauli-nonuniform-cycle-error-tolerance"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingNonuniformTolerance.sharp_nonuniform_cyclic_tolerance"),
                H("The attained single and paired inequality threshold"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix the two marginal laws and the XOR law, and suppose that some common "
                        + "nonnegative Pauli table realizes them. In either cycle, take the signed "
                        + "table at the measured means. An inequality chooses a cell from each "
                        + "of its four blocks. Its offset is sixteen times the sum of the chosen "
                        + "signed entries, and its normal is the sum of their sign triples.")),
                    Paragraph(Text(
                        "The least tolerance is the maximum of zero and the certificate ratios. "
                        + "For a single inequality or an equal average of two whose combined normal "
                        + "lies on a coordinate axis, divide the negated offset by the sum of the "
                        + "absolute normal coordinates. A zero normal contributes zero. At the "
                        + "resulting tolerance an actual common table realizes a corrected record.")),
                    Paragraph(Text(
                        "Finite box duality reduces feasibility to row-stochastic cell weights. "
                        + "On each sign region a linear objective has an extreme minimizer. With "
                        + "two active sign constraints, the four column masses are 1 plus or minus "
                        + "one common parameter. Hall matching after half-integer rounding gives "
                        + "two supported selections whose average preserves the active constraints. "
                        + "Support and the active constraints determine an extreme point. The other "
                        + "nonzero normals admit a single selection."))),
                DescribeRole.Theorem)),
        []));
}
