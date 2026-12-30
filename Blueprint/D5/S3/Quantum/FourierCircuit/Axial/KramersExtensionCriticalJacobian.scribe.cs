using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit.Axial;
internal sealed class KramersExtensionCriticalJacobianDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "KramersExtensionCriticalJacobian", H("Literal normalized fourth-frame residue Jacobian and critical determinant"), Blocks(
            Describe.Lean(DescribeId.Create("cyclic-residual-expansion"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.cyclic_residual_expansion"),
                H("Exact cyclic residual first-order coefficient"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual three-cycle cross autocorrelation of an affine real row update has exactly its displayed constant, linear and quadratic terms."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("relative-first-tangent-update"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.relative_first_tangent_update"),
                H("Actual first relative quaternion component transports the tangent"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a fixed actual quaternion row and variable row right tangent, protected firstRelative of the affine update equals the affine update using the relative row right tangent."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("relative-second-tangent-update"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.relative_second_tangent_update"),
                H("Actual second relative quaternion component transports the tangent"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same exact component multiplication law holds for protected secondRelative; no independent phase choice is introduced."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("extension-residual-expansion"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extension_residual_expansion"),
                H("Four actual quaternion extension residuals have the stated linear coefficient"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact relative-update identities and cyclic expansions compose to give the literal four complex residual first-order coefficient and its quadratic remainder."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("extensionlinear-gauge-shift"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extensionLinear_gauge_shift"),
                H("Common right-circle tangent leaves the actual extension derivative unchanged"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Adding one real scalar to all three axial right tangent entries changes neither actual own nor relative derivative; both component phase signs are included."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("extension-nongauge-kernel-iff"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extension_nongauge_kernel_iff"),
                H("Non-gauge tangent kernel is equivalent to a nonzero normalized slice kernel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Subtract the zeroth axial tangent from all axial entries to impose t(0)=0 while preserving the actual residue derivative. Non-gauge means some axial difference or transverse tangent is nonzero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("extensionjacobian-entry"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extensionJacobian_entry"),
                H("Each actual Jacobian column is its unit-coordinate residue tangent"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The real eight-by-eight matrix is built from the actual derivative on the normalized eight-coordinate slice; each entry is its literal corresponding unit-coordinate response."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("extensionjacobian-mulvec"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extensionJacobian_mulVec"),
                H("Actual matrix action equals the normalized residue derivative"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The real matrix multiplication on the eight actual coordinates exactly equals the normalized physical extension residual first-order coefficient, with real/imaginary row ordering fixed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("extensionjacobian-det-zero-iff"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extensionJacobian_det_zero_iff"),
                H("One actual determinant detects precisely a non-gauge tangent kernel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact coordinate packing and unpacking, the real linearity of the literal residue derivative, actual matrix action, and the pinned matrix singular-kernel equivalence prove that determinant zero of the normalized Jacobian is equivalent to a non-gauge nine-variable extension tangent kernel. The physical smooth right-circle quotient and compactness/IFT argument implying a critical quartet if any all-independent one exists remain separately written. This does not assert singularity for every actual quaternionic quartet or unrestricted complex MUB6 absence."))), DescribeRole.Theorem)
        )));
}
