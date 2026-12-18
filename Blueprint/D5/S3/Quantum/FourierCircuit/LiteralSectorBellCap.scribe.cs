using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class LiteralSectorBellCapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual spinor complement and its rank-two Bell cap",
        H("The actual spinor complement and its rank-two Bell cap"), Blocks(
            Paragraph(Text("Wenlin Zhang (AlyciaBHZ) derived the literal complement and Bell cap. " +
                "Source https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7505589044")),
            Describe.Lean(DescribeId.Create("mub-literal-sector-complement"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_as_tensor"),
                H("The scaled spinor complement is a scalar identity plus the Pauli tensor sum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose any finite number n of independently unit-normalized pairs of complex qubit spinors. " +
                    "Use ordered product coordinates and the determinant-one mate J(u) = (−conj(u₁), conj(u₀)). " +
                    "The crossed outer products use u ⊗ J(v) and J(u) ⊗ v. " +
                    "The Pauli convention has upper-right entry x − iy and lower-left entry x + iy, " +
                    "with y = 2 Im(conj(u₀)u₁) for the Bloch vector. " +
                    "For each pair the single-site terms cancel. Subtracting one third of the sum of the crossed terms " +
                    "from identity gives Q. Let T be the sum of the Pauli tensor products built from those same spinors. " +
                    "Each pair contributes one identity term to the cancellation, so 6Q = (6 − n)I + T. " +
                    "For the original four pairs this is 6Q = 2I + T."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-literal-sector-two-mode-cap"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_two_mode_cap"),
                H("The absolute-value cap characterizes positivity of the four-pair complement"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For four normalized pairs, supply two real unit orthogonal axes on each site " +
                    "and an exact two-mode expression for the actual tensor with real coefficients a and b. " +
                    "Reverse the left axis of each negative coefficient independently to express the same modes " +
                    "with coefficients |a| and |b|. The resulting Pauli tensors P and R are Hermitian involutions. " +
                    "Anticommutation on each site makes them commute, and the traces of P, R and PR vanish. " +
                    "Thus (I − P)(I − R) has trace four and a nonzero column that is a common −1 eigenvector. " +
                    "Testing positivity of 6Q along that column gives |a| + |b| ≤ 2. Conversely, each I + S " +
                    "for S equal to P or R is positive semidefinite because (I + S)ᴴ(I + S) = 2(I + S). " +
                    "At the cap, the identity term (2 − |a| − |b|)I and the two terms |a|(I + P) and |b|(I + R) " +
                    "have nonnegative weights. Their sum is 6Q, so Q is positive semidefinite. " +
                    "This includes zero coefficients and equality. Positivity implies the original signed cap a + b ≤ 2. " +
                    "When the supplied coefficients are the actual nonnegative singular values, positivity caps their sum."))),
                DescribeRole.Theorem),
            Paragraph(Text("Zhang also reported an exact rational interval replay excluding the common real Hadamard " +
                "joint-eigenframe slice with three rank-three sector Grams and orthogonal kernels, including unbalanced " +
                "profiles. The reported [0,3]³ certificate has 688 splits and 689 leaves (14 PSD, 331 paired Heron, " +
                "344 cap) and depth 16. The original registration records this written certificate and its replay. " +
                "The exclusion concerns that slice.")),
            Paragraph(Text("General extraction of the real SVD axes and rank-to-frame assembly remain open for the " +
                "literal chart. Physical assembly of the chart and sector positivity for arbitrary common-C3 inputs, " +
                "general shared-frame existence, and unrestricted MUB6 also remain open.")))));
}
