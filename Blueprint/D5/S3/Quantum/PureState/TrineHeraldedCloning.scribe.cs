using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PureState;

internal sealed class TrineHeraldedCloningDocument : IScribeDocumentDefinition
{
    private const string ModulePath = "D5/S3/Quantum/PureState/TrineHeraldedCloning.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp Gram feasibility thresholds for exact heralded cloning of the trine.",
        H("Two-to-three heralded cloning of the trine"),
        Blocks(
            Paragraph(Text(
                "Both editions of Quantum Geometry §14.1 use the overlaps of the normalized "
                + "qubit kets ψⱼ = (1, ωʲ)/√2 for j = 0, 1, 2, with ω a primitive cube root "
                + "of unity. Let A and B be the Gram matrices of the two-copy input kets and "
                + "the three-copy target kets, respectively.")),
            Describe.Lean(
                DescribeId.Create("trine-copy-grams"),
                DeclarationHandle.Create(ModulePath + "trine_copy_grams"),
                H("Copy Gram matrices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Set vⱼ = conj(ωʲ)/√3, P = vv*, and let J be the all-ones matrix. "
                        + "Then A = (3/4)(I + P) and B = (9/8)I − J/8. The overlap of "
                        + "single copies is (1 + t)/2 with t = conj(ωⁱ)ωʲ, and tensor products "
                        + "raise that overlap to the copy count. Off the diagonal, t is a "
                        + "nontrivial cube root and satisfies (1 + t)² = t and (1 + t)³ = −1."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "For uniform success probability p, let C be the positive semidefinite unit-diagonal "
                + "Gram of success flags. The Hadamard product B ∘ C describes the cloned kets with "
                + "those flags attached. The required failure Gram is R = A − p(B ∘ C), where "
                + "B ∘ C = (9I − C)/8.")),
            Describe.Lean(
                DescribeId.Create("unrestricted-threshold"),
                DeclarationHandle.Create(ModulePath + "unrestricted_threshold"),
                H("Unrestricted threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For p ≥ 0, a positive semidefinite unit-diagonal C with R positive "
                        + "semidefinite exists exactly when p ≤ 4/5. Put Q = I − P. Positivity "
                        + "of the compression QRQ gives 0 ≤ tr(QR), and positivity of C gives "
                        + "tr(QC) ≤ tr(C) = 3. Hence tr(QR) ≤ 3/2 − (15/8)p."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unrestricted-attainment"),
                DeclarationHandle.Create(ModulePath + "unrestricted_attainment"),
                H("Unrestricted endpoint"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At p = 4/5 the choice C = (3/2)(I − P) is positive semidefinite "
                        + "with unit diagonal and gives R = (3/5)P. The flag kets "
                        + "(1, ω²ʲ)/√2 have this success Gram. The amplitudes ωʲ/√5 "
                        + "in a separate failure line have the failure Gram."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("one-dimensional-threshold"),
                DeclarationHandle.Create(ModulePath + "one_dimensional_threshold"),
                H("Threshold for every one-dimensional flag"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every complex vector z with unit-modulus entries the one-dimensional "
                        + "flag Gram is zz*, with flag amplitudes conj(zⱼ) in the chosen convention. "
                        + "For p ≥ 0 its residual is positive semidefinite exactly when p ≤ 2/3. "
                        + "A nonzero vector orthogonal to both v and z tests the scalar coefficient "
                        + "3/4 − (9/8)p. This argument allows every choice of label phases."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("one-dimensional-attainment"),
                DeclarationHandle.Create(ModulePath + "one_dimensional_attainment"),
                H("One-dimensional endpoint"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At p = 2/3 the failure Gram is (3/4)P + zz*/12, a positive "
                        + "combination of outer products for every admissible z. The common "
                        + "flag zⱼ = 1 is one choice. In either model, smaller probabilities "
                        + "follow by interpolating between A and the endpoint residual."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The physical realization uses the Gram argument of Chefles, Jozsa and Winter, "
                + "Theorem 3 and equation (9). Factor C into unit flag vectors and R into "
                + "unnormalized failure vectors. Place the flagged target vectors scaled by √p "
                + "in the success sector and the failure vectors in an orthogonal sector. Their "
                + "combined Gram equals A, so the input and output linear combinations have "
                + "the same inner products and define one isometry on the input span. Conversely "
                + "the two sectors of an isometry yield these two Gram contributions. "
                + "The Lean statements compute the copy Grams and settle the matrix feasibility "
                + "and attaining matrices. The dilation argument is supplied by that theorem.")),
            Paragraph(Text(
                "Anthony Chefles, Richard Jozsa and Andreas Winter, On the existence of physical "
                + "transformations between sets of quantum states, Theorem 3, "
                + "https://arxiv.org/pdf/quant-ph/0307227#page=6")))));
}
