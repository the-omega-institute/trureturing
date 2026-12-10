using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid;

internal sealed class PhylogeneticHahnResidueDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/grinbergliber2026phylogenetic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Hahn series embedding and residue over the original field.", "evidence-not-specified-by-formal-manifest"),
        H("Hahn series embedding and residue over the original field"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("phylogenetic-hahnresidue-tohahn"),
                DeclarationHandle.Create(Module + ".toHahn"), H("Embedding finitely supported exponents"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Map each group algebra monomial to the corresponding Hahn monomial with the same coefficient."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("phylogenetic-hahnresidue-coeff-tohahn"),
                DeclarationHandle.Create(Module + ".coeff_toHahn"), H("Coefficient preservation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The coefficient of each exponent is preserved by the Hahn embedding."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-hahnresidue-ordertop-tohahn"),
                DeclarationHandle.Create(Module + ".orderTop_toHahn"), H("Order of a nonzero leading coefficient"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If coefficients below an exponent vanish and the coefficient at that exponent is nonzero, the order of the Hahn image is exactly that exponent."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-hahnresidue-v"),
                DeclarationHandle.Create(Module + ".v"), H("Multiplicative valuation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The multiplicative valuation is the order with reversed ordering, including zero at infinite order."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("phylogenetic-hahnresidue-v-le-iff"),
                DeclarationHandle.Create(Module + ".v_le_iff"), H("Reversed order comparison"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Comparing multiplicative valuations is equivalent to comparing Hahn orders in the reverse direction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-hahnresidue-residue"),
                DeclarationHandle.Create(Module + ".residue"), H("Constant coefficient in the valuation subring"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Sending an integral Hahn series to its coefficient at zero defines a homomorphism to the original field. Only pairs of zero exponents contribute to the constant term of a product of integral series."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("phylogenetic-hahnresidue-residue-eq-zero-iff"),
                DeclarationHandle.Create(Module + ".residue_eq_zero_iff"), H("Kernel of the residue map"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An integral Hahn series has zero residue exactly when its multiplicative valuation is strictly below one."))),
                DescribeRole.Theorem))));
}
