using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class ReflectionUnitSupplierDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reflection-fixed reduction of the integral norm witness.",
        H("Reflection-fixed reduction of the integral norm witness"),
        Blocks(
            Describe.Lean(DescribeId.Create("norm-iff-reflection-power"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionUnitSupplier.norm_iff_reflection_power"),
                H("An exact additive norm-one certificate through the reflected unit carrier"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let U be an additive commutative group, S and R additive endomorphisms, N an integral-valued additive map, and e the chosen golden generator with N(e)=p. Assume p>0, 2h=p+1, the given reflection involution and sign laws, S^p=id, the stated conjugation relation, rotation invariance of N, and the orbit-sum identity. There is y with N(y)=1 exactly when there are R-fixed b and y with py=e−comb(S,p,h,b). The forward proof constructs a reflected norm-one element and telescopes the nested rotation sum. Using this as a number-field unit test requires identifying these operators and maps on the integral units of the genuine reflection extension."))), DescribeRole.Theorem))));
}
