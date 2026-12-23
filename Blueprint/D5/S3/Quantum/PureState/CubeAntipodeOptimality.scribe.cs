using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PureState;

internal sealed class CubeAntipodeOptimalityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/PureState/CubeAntipodeOptimality.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact antipodal preparation from identical cube rays.",
        H("Exact antipodal preparation from identical cube rays"),
        Blocks(
            Paragraph(Text("The promised qubit is one of the eight cube rays. In the chosen coordinates its "
                    + "spinor is proportional to (1,z), where the squared modulus u satisfies 1+u²=4u and "
                    + "z⁴=u². The input space is the full N-qubit tensor space. The squared norm of the "
                    + "repeated spinor is (1+u)ⁿ.")),
            Describe.Lean(
                DescribeId.Create("cube-antipode-tensor-trace"),
                DeclarationHandle.Create(Module + "tensor_spinor_trace"),
                H("Normalizing the full tensor input"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every number of copies and every promised input, the "
                    + "trace of the repeated spinor projector is (1+u)ⁿ. The computational basis "
                    + "partitions by Hamming weight, which gives exactly the binomial sum."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cube-antipode-three-copy-zero"),
                DeclarationHandle.Create(Module + "at_most_three_tensor_zero"),
                H("Zero success through three copies"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A completely positive map that annihilates the original qubit direction on every "
                    + "promised input vanishes on each of those input projectors. Compress each Kraus "
                    + "operator to the Dicke sector. The two latitudes and four azimuths force every "
                    + "coefficient in its two row polynomials to vanish."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cube-antipode-four-copy-upper"),
                DeclarationHandle.Create(Module + "four_tensor_cp_upper"),
                H("The pointwise four-copy upper bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose a trace-nonincreasing completely positive success map sends each of the eight normalized four-copy inputs to a nonnegative multiple of its exact antipodal projector. Its success probability on each input is at most two thirds. The overlap constraints "
                    + "restrict each compressed Kraus operator to the same three-dimensional input "
                    + "support, whose probability on each promised ray is two thirds."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cube-antipode-four-copy-attainment"),
                DeclarationHandle.Create(Module + "four_tensor_attains"),
                H("Two thirds are attained on every ray"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("One completely positive trace-nonincreasing map takes every normalized four-copy "
                    + "input to two thirds of the normalized antipodal projector on the full input space."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cube-antipode-five-copy-exact"),
                DeclarationHandle.Create(Module + "at_least_five_exact"),
                H("A deterministic channel for every larger input"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every N at least five, one completely positive trace-preserving channel sends "
                    + "each normalized input to its normalized antipodal projector. Five copies use the "
                    + "Dicke-sector channel and a fixed output outside that sector. The other copies can "
                    + "be traced out before the channel."))),
                DescribeRole.Theorem))));
}
