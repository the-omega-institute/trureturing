using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class AffineTermShiftDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Algebra/AffineWalsh/AffineTermShift";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The low halves of fixed expressions on ordinary inputs admit exact affine normal forms.",
        H("Low halves on ordinary inputs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("comp-only-shift-iff"),
                DeclarationHandle.Create(Gid + ".comp_only_shift_iff"),
                H("Composition gives constants and single-variable affine functions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "An ordinary input has zero multiplier. In a composition-only term, "
                    + "a left operand containing a variable has zero multiplier and erases "
                    + "the contribution of the right operand. Otherwise the fixed left "
                    + "operand acts affinely on the right operand. The same variable supplies "
                    + "all three axes. A single composition realizes any such affine "
                    + "function. With no variables only constants occur."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("xor-shift-iff"),
                DeclarationHandle.Create(Gid + ".xor_shift_iff"),
                H("Composition and XOR give all coordinatewise affine sums"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The multiplier of each subexpression is fixed on ordinary inputs. "
                    + "Composition distributes this multiplier through the affine sum of the "
                    + "right operand and adds the shift of the left operand. XOR adds the "
                    + "coefficients for repeated occurrences of each variable. Two copies "
                    + "of the same input cancel under XOR. To realize a prescribed sum, "
                    + "compose a literal with each input and XOR the results with the "
                    + "constant term. An empty sum gives just this constant. The XOR of two "
                    + "distinct inputs changes when either input alone changes, so composition "
                    + "alone cannot realize it."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("no-data-nand"),
                DeclarationHandle.Create(Gid + ".no_data_nand"),
                H("Ordinary Boolean NAND has a different four-corner sum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Use zero and twenty-one as the two Boolean input words. In the order "
                    + "both zero, only the second true, only the first true, both true, "
                    + "NAND requires low halves 21, 21, 21, 0. Their XOR is 21. Every fixed "
                    + "term has an affine low half with four-corner XOR zero, so none can "
                    + "match all four low halves."))),
                DescribeRole.Theorem))));
}
