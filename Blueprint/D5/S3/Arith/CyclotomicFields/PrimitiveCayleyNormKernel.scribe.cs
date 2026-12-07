using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class PrimitiveCayleyNormKernelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Primitive Cayley norm-kernel readout",
        H("Primitive Cayley norm-kernel readout"), Blocks(
            Describe.Lean(DescribeId.Create("primitive-cayley-norm-kernel"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/PrimitiveCayleyNormKernel.primitive_local_norm_kernel"),
                H("A primitive Cayley quotient's cardinal determines every p-grade truncation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The residue field and primitive uniformizer relation force a genuine ideal of relations, not just a bound. The norm-kernel interpretation assumes the separate arithmetic identification of the localized class groups."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("primitive-cayley-rotation-fixed-line"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/PrimitiveCayleyNormKernel.rotation_fixed_line"),
                H("The top surviving uniformizer grade is the rotation-fixed line"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The endpoint gives an exact divisibility equivalence, including the obstruction to any lower grade moving into the fixed line."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("primitive-cayley-reflected-line"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/PrimitiveCayleyNormKernel.reflection_scalar_on_grade"),
                H("Reflection acts on a surviving grade by its parity sign"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The reflection sends the Cayley coordinate to its negative and acts trivially on residue coefficients. The exact parity is retained before assembling signed elementary divisors in the arithmetic application."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("primitive-cayley-adjacent-class-tail"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/PrimitiveCayleyNormKernel.adjacent_class_number_tail"),
                H("A strict observed width starts the full scalar tail"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The tail follows once actual widths are nonincreasing, factor degrees are nondecreasing, and the below-degree scalar-step implication is supplied. This is not an unconditional statement about number fields or Wall–Sun–Sun primes."))),
                DescribeRole.Theorem))));
}
