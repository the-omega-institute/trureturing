using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.QuadraticModulus;

internal sealed class TupleReplacementDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One common full test admits actual same-modulus replacements in every literal slot.",
        H("The exact common-test gain"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-literal-common-test-replacement"),
            DeclarationHandle.Create("D5/S3/Quantum/Matrix/QuadraticModulus/TupleReplacement.exists_common_test_replacements"),
            H("Physical replacements with fixed common Hermitian tests"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Fix any finite slot set and finite "
                + "complementary complex index type I. In every slot fix two "
                + "real scalar blocks, two Hermitian complementary blocks "
                + "and an actual two-column coupling with zero full complex "
                + "cancellation. Fix ONE pair of Hermitian tests on the FULL "
                + "Unit+I space before choosing replacements. There exists "
                + "one compatible replacement coupling per literal slot. "
                + "Every reconstructed original has exactly the original "
                + "quadratic modulus, both component traces are preserved, "
                + "and hence the actual sum of the input moduli is unchanged. "
                + "Each delta is twice the evaluated actual support radical "
                + "minus twice the original coupling pairing, and is "
                + "nonnegative. At the SAME fixed full tests, the new total "
                + "pairing minus the old total pairing equals EXACTLY the "
                + "sum of these deltas. The totals themselves MAY differ. "
                + "This statement uses common displayed block coordinates; "
                + "individual unitary coordinate transport and an actual "
                + "same-p Schatten normer/duality bridge are further "
                + "obligations for the complete all-original norm consumer. "
                + "Neither an unconditional all-p norm improvement nor "
                + "original sharpness is claimed by this algebraic statement."))),
            DescribeRole.Theorem))));
}
