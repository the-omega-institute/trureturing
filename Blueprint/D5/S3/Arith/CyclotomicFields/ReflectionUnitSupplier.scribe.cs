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
                H("An exact relative-norm exponent-one certificate through the reflected unit carrier"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let U be an additive commutative group, S and R additive endomorphisms, N an integral-valued additive map, and e the chosen golden generator with N(e)=p. Assume p>0, 2h=p+1, R(e)=−e, R²=S^p=id, RS^h=S^(p−h)R, NS=N, NR=−N, and Σ_(i<p) S^i y=N(y)e for every y. There is y with N(y)=1 exactly when there are R-fixed b and y with py=e−Σ_(i<p)Σ_(j<i)S^(j+h)b. The forward proof constructs a reflected norm-one element and telescopes the nested rotation sum. Using this as a number-field unit test requires identifying the integral unit carrier, treating signs and torsion, taking N as the exponent of the chosen base unit in the relative norm, and identifying the operators on the genuine reflection extension."))), DescribeRole.Theorem))));
}
