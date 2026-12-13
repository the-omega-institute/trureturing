using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class GoldenReflectionUnitProductDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two-reflection unit products and one Hilbert-Ninety coordinate",
        H("Two-reflection unit products and one Hilbert-Ninety coordinate"), Blocks(
            Describe.Lean(DescribeId.Create("golden-reflection-unit-product-exact-index"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenReflectionUnitProduct.product_index"),
                H("The two signed factors give the reflected product index"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A written signed coinvariant supplier gives the exact sizes of the two cyclic factors in any genuine anti-ray layer; the integer endpoint multiplies these sizes. No golden WSS layer is assumed to exist."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("golden-reflection-unit-product-exponent-coordinate"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenReflectionUnitProduct.ramification_exponent_iff"),
                H("Ramification kills precisely the admissible extension coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two-generator relations turn the exponent condition into exact divisibility of one Hilbert-Ninety coordinate. The actual valuation supplier and Smith interpretation remain written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("golden-reflection-cyclic-derivative-image"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenReflectionUnitProduct.cyclic_derivative_image"),
                H("The cyclic integer derivative has a single weighted congruence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On the augmentation lattice an integral primitive exists with zero sum exactly when the weighted sum is a multiple of the cycle length."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("golden-reflection-regulator-lattice-image"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenReflectionUnitProduct.two_reflection_lattice_image"),
                H("Two explicit congruences characterize the signed reflection log lattice image"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The native endpoint describes the actual two-reflection integer normalization. The written residue and regulator calculation gives index m squared. In a genuine golden split layer with marked-minus exponent b this gives p^n h(L)/h(E)^2=p^b; in a genuine inert layer Chevalley's formula gives p-class triviality and unit-product index p^(2n). The class field and analytic class-number steps are written; no Wall-Sun-Sun prime is established."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("golden-reflection-regulator-mark-surjective"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenReflectionUnitProduct.two_reflection_mark_surjective"),
                H("The two lattice coordinates are independently attainable"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit ambient integer vectors make the congruence map onto both residue factors for m greater than one, so the written index has no hidden factor."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("golden-inert-different-geom"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenReflectionUnitProduct.different_identity"),
                H("The inert conductor sum separates at the exact trace depth"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite conductor sum is (n+1) times p to the n, less one and the geometric sum."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("golden-inert-critical-trace-floor"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenReflectionUnitProduct.trace_floor_critical_after"),
                H("The trace ideal jumps immediately after the critical power"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The displayed integer floor separates s from s+1. The local trace-ideal identity and conductor identification are written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("golden-inert-critical-derivative-slot"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenReflectionUnitProduct.critical_derivative_slot"),
                H("The critical derivative term has a forced slot and valuation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Distinct residues isolate the derivative term. The written Newton and inertia proof gives normalized trace residue one for a norm-p uniformizer in a genuine inert golden layer; existence of such a layer is not asserted."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("golden-split-inert-jump-line-sign"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenReflectionUnitProduct.jump_line_product"),
                H("The ramification jump-line product is minus the Frobenius sign"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite-field proof compares the p-power of one nonzero generator with the product along the rational prime-field line. Inert and split attachment to actual local fields is a written argument."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("golden-split-inert-trace-product"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenReflectionUnitProduct.critical_trace_residue_product"),
                H("The jump products and norm residue give the normalized trace factor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite product keeps the split or inert residue sign and the local norm-unit contribution separate. This imposes a condition on genuine layers, not their existence."))), DescribeRole.Theorem))));
}
