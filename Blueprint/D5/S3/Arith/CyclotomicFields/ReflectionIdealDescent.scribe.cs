using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class ReflectionIdealDescentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reflection-unit Hilbert–90 descent and the golden norm exponent",
        H("Reflection-unit Hilbert–90 descent and the golden norm exponent"), Blocks(
            Describe.Lean(DescribeId.Create("reflection-descent-ramified-pair"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionIdealDescent.ramified_pair_valuation"),
                H("The first wild jet controls both ramified valuations"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The break-one uniformizer has nonzero first digit. Its coefficient is the Hilbert–90 lift valuation modulo p, and reflection pairs the two valuations."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflection-descent-norm-exponent"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionIdealDescent.one_lift_detects_norm"),
                H("A single lift detects the golden unit norm"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the written ideal descent and after two actual independent jets certify the full quotient, one unit norm exponent generates the residual norm image."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflection-auxiliary-split-cocycle"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionIdealDescent.AuxiliaryResidueNorm.split_cocycle_product"),
                H("Split residue norms are triangular products modulo p-th powers"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Successive cyclic coboundary equations telescope, so the unknown lifting unit only contributes a p-th power to the product."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflection-auxiliary-eliminant"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionIdealDescent.AuxiliaryResidueNorm.residue_wild_elimination"),
                H("An auxiliary character reads the zero-wild-jet combination without a lift"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two actual reflection units and their first jets suffice under the written split-field and norm-image hypotheses. The theorem verifies the finite multiplicative eliminant; Chebotarev and the actual-field attachment are written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-ray-class-skew-coefficient"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionIdealDescent.SplitRayFrobenius.root_free_artin_gate"),
                H("The exact quadratic coefficient is a root-free splitter test"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The arithmetic residue comparison and explicit auxiliary controls are checked. Identifying the anti ray quotient with a global extension uses written class field theory; no golden exceptional prime is claimed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-fixed-artin-generator-collapse"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionIdealDescent.RamifiedPrimeUnitNorm.fixed_hits_quotient"),
                H("A ramified fixed class that hits the quotient collapses the class chain"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The native nilpotence argument and unique fixed lift are paired with literal opposite-prime Fermat digits. The interpretation as a genus Frobenius and the ambiguous-class norm index are written number-field arguments."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-degree-twenty-five-actual-norm-data"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionIdealDescent.HigherAntiNorm.sqrt89_degree25_data"),
                H("The literal square-root-89 data opens a degree-25 anti layer"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact norm, square-root lift, principal logarithmic coordinate and wild depth are native. Identifying the degree-25 p-class group and integral unit norm uses the written anti-ray and cyclotomic companion proof."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-golden-trace-one-opposite-digit"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionIdealDescent.TraceDefect.trace_one_opposite"),
                H("Trace-one prime generators have an exact opposite Fermat digit"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The nilpotent quadratic-root correction is native over the residue ring. The golden-prime attachment, class tower termination and equivalent rational Fermat comparator are written; this gives no exceptional prime."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-actual-nonunit-two-layer-budget"), DeclarationHandle.Create("D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent.Nonunit191.signed_profile"),
                H("The first-layer unit defect and second genus image force both signed profiles"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Local powers and the signed two-layer deduction are native. The actual principal generators and the norm factorization come from independently replayed exact class-field and resultant certificates; their field attachment is written."))), DescribeRole.Theorem))));
}
