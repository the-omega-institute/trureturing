using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;

internal sealed class MarginalAbelianSaturationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "MarginalAbelianSaturation",
        H("Prescribed modular saturation constraints from sparse categorical incidence"), Blocks(
            Describe.Lean(DescribeId.Create("marginal-abelian-block-signed-lattice"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.signed_lattice"),
                H("Signed lattice witness for one modulus"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "On the pair of cycles, an auxiliary alternating matching may carry opposite signed counts. Every integral residue gives a signed table at the unit target, establishing membership in the incidence-column lattice without asserting a nonnegative realization."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-abelian-block-divisibility"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.block_dvd_iff"),
                H("Exact divisibility obstruction for one modulus"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Uniform first and second cycle margins force a constant matching allocation on each cycle. Zero auxiliary margins force all its nonnegative entries to vanish. At a nonnegative scale m, the remaining prescribed third margin is realizable precisely when the cycle half-length divides m times the residue."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-abelian-family-signed-lattice"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.actual_signed_family"),
                H("Signed lattice witnesses on the actual dependent carrier"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For an arbitrary finite indexed family of moduli and integral residues, combine the signed cyclic witnesses on the literal dependent sum of cell carriers. All first and second owner margins and all nondefault third-owner margins have the specified unit target."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-abelian-family-divisibility"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.actual_family_divisibility"),
                H("Exact simultaneous marginal saturation constraints"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "With prescribed residues between zero and their respective cycle half-lengths, there is a nonnegative integer table on the actual dependent carrier at scale m if and only if every modulus divides m times its residue. This uses literal categorical marginal maps with one shared default third category, not an independently abstracted congruence model."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-abelian-default-margin"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.actual_default_margin"),
                H("The shared default margin is determined exactly"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The total first-owner mass and the named nondefault third-owner masses determine the remaining common default category. Its prescribed count equals the sum of the differences between the moduli and their residues, multiplied by the scale."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-abelian-positive-multiple"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.family_positive_multiple"),
                H("A positive feasible saturation scale"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For an arbitrary finite family of permitted residues, the product of the cycle half-lengths yields a positive feasible scale. Together with the unit signed witness this proves membership of the target in the normalization of its marginal semigroup. It does not assert that all entries of the resulting table are strictly positive."))), DescribeRole.Theorem),
            Paragraph(Text("The accompanying written argument identifies the obstruction lattice quotient with an arbitrary finite direct product of cyclic groups, and the least positive scale with the order of the residue element. The sharp realization bound for arbitrary balanced integer imbalance matrices is also written-level. These group-theoretic identifications and arbitrary-matrix claims are not separately formalized by the Lean declarations. Auxiliary cycle margins are deliberately zero; no claim is made for unrestricted full Cartesian tables or a fully positive target on the auxiliary support.")))));
}
