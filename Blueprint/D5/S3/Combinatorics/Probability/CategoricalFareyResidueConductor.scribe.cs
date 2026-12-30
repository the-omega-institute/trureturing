using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalFareyResidueConductorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalFareyResidueConductor", H("Sharp residue mechanisms for integral simplex scale spectra"), Blocks(
            Paragraph(Text("Two quantitative mechanisms for the universal Farey positive-scale spectrum are proved here against the actual normalized coin and lifted simplex stripe interfaces. The first improves the residue-word length for gcd-one coin families with no coprime pair by splitting the modulus into a cyclic quotient and its subgroup. The second reflects the literal fractional ray coefficients of an integral target to reduce an even residue height. Both produce actual integral points in the stripe chamber at the improved thresholds, not merely estimates on a separate scalar model. Establishing the complete all-determinant Farey equivalence from terminal chamber geometry and the Farey scale lower bounds is a separate theorem and is not claimed by this module.")),
            Describe.Lean(DescribeId.Create("two-stage-residue-bound"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.two_stage_residue_bound"),
                H("Exact two-stage residue path"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the existing shortest path modulo the gcd, then a coprime multiplication in the residual quotient to obtain an actual list of coin indices modulo the original coin. Its length is at most g−1 plus a/g−1."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-stage-coin-conductor"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.two_stage_coin_conductor"),
                H("Actual two-stage coin completion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An explicit word-length bound and maximal coin bound give a representable height: the constructed residue representative cannot exceed the target, because their difference is divisible by the starting coin. Append actual copies of that coin."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("proper-gcd-half-length"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.proper_gcd_half_length"),
                H("Proper nontrivial gcd halves the path bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The product of the nontrivial gcd and its quotient equals the original modulus. Both factors are at least two, giving the exact half-length inequality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("no-coprime-pair-coin-conductor"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.no_coprime_pair_coin_conductor"),
                H("Improved gcd-one numerical semigroup conductor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive coins of total gcd one but no coprime pair, find a coin with a proper nontrivial gcd against a selected coin. The two-stage path argument yields an actual coin list whenever the height is at least floor(W squared / 2)−W+1."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("no-coprime-pair-simplex-grid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.no_coprime_pair_simplex_grid"),
                H("Actual gcd-one simplex stripe grid"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The independently proved improved coin conductor supplies nonnegative coefficients of the original integral lifted rays at the prescribed height; the prior actual ray-combination theorem then supplies the stripe lattice point."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflected-even-height-representative"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.reflected_even_height_representative"),
                H("Reflected integral even-height representative"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Floor the actual existing real ray coordinates for both the integral target and its negative. The two fractional coefficient vectors sum coordinatewise to at most one; both representative heights have the target parity, and the smaller is at most half the sum of the ray heights."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("even-height-simplex-grid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.even_height_simplex_grid"),
                H("Improved actual even-height simplex grid"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A nonsingular integral lifted-ray panel spans the ambient integer target over the reals. Use the reflected even residue representative and the existing normalized coin conductor; the remaining even height meets its threshold at the stated improved scale, giving an actual integral stripe grid."))), DescribeRole.Theorem)
        )));
}
