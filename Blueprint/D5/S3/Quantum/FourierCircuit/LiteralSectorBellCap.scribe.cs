using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class LiteralSectorBellCapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual spinor complement and its rank-two Bell cap",
        H("The actual spinor complement and its rank-two Bell cap"), Blocks(
            Paragraph(Text("Wenlin Zhang (AlyciaBHZ) derived the literal complement and Bell cap in PR #41616. " +
                "Original registration https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7505589044.")),
            Describe.Lean(DescribeId.Create("mub-literal-sector-complement"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_as_tensor"),
                H("The actual complement of four spinor pairs becomes the literal Pauli operator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose four pairs of independently unit-normalized complex qubit spinors. " +
                    "Use ordered product coordinates and the determinant-one mate J(u) = (−conj(u₁), conj(u₀)). " +
                    "The crossed outer products use u ⊗ J(v) and J(u) ⊗ v. " +
                    "The Pauli convention has upper-right entry x − iy and lower-left entry x + iy, " +
                    "with y = 2 Im(conj(u₀)u₁) for the Bloch vector. " +
                    "For each pair the single-site terms cancel. Subtracting one third of the sum of the crossed terms " +
                    "from identity gives Q. Then 6Q equals twice identity plus the sum of the four Pauli tensor products " +
                    "built from those same spinors."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-literal-sector-two-mode-cap"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_two_mode_cap"),
                H("Actual complement positivity bounds the sum of two supplied coefficients"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Supply two real unit orthogonal axes on each site, a two-mode expression " +
                    "for the actual tensor, and positive semidefiniteness of Q. Anticommutation on each site " +
                    "makes the paired Pauli tensors P and R commute and square to identity. The traces of P, R " +
                    "and PR vanish. Thus (I − P)(I − R) has trace four. A nonzero column is a common eigenvector " +
                    "with eigenvalue −1 for both tensors. Testing positivity of 6Q along that column gives a + b ≤ 2 " +
                    "for all supplied real coefficients, including zero coefficients and equality. When the supplied " +
                    "coefficients are the actual nonnegative singular values, the same bound caps their sum."))),
                DescribeRole.Theorem),
            Paragraph(Text("Zhang also reported an exact rational interval replay excluding the common real Hadamard " +
                "joint-eigenframe slice with three rank-three sector Grams and orthogonal kernels, including unbalanced " +
                "profiles. The reported [0,3]³ certificate has 688 splits and 689 leaves (14 PSD, 331 paired Heron, " +
                "344 cap) and depth 16. The original registration records this written certificate and its replay. " +
                "The exclusion concerns that slice.")),
            Paragraph(Text("General extraction of the real SVD axes and rank-to-frame assembly remain open for the " +
                "literal chart. Physical assembly of the chart and sector positivity for arbitrary common-C3 inputs, " +
                "general shared-frame existence, and unrestricted MUB6 also remain open. " +
                "The #41463 and #43224 developments concern separate routes.")))));
}
