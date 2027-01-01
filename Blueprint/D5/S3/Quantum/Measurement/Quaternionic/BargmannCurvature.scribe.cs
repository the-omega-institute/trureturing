using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Quaternionic;
internal sealed class BargmannCurvatureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "BargmannCurvature", H("Quaternionic Bargmann cubic curvature and mixed channels"), Blocks(
            Describe.Lean(DescribeId.Create("strict-endpoint-defect"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Quaternionic/BargmannCurvature.strict_endpoint_defect"),
                H("Strict cubic endpoint defect"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Positive carrier slopes and a strictly positive middle Gram determinant force a strict endpoint defect at one of the two neighboring rows. The extrapolated first upper-support boundary and the nonzero middle weight are explicit hypotheses; the zero middle-weight branch and physical anchor reduction are separate written arguments."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("supplier-mixed-row-product"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Quaternionic/BargmannCurvature.supplier_mixed_row_product"),
                H("Literal relative quaternion mixed row product"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three one-flip cycle products multiply to minus the product of off-diagonal component masses times the unflipped cycle, using the protected firstRelative and secondRelative supplier."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mixed-adjacent-product"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Quaternionic/BargmannCurvature.mixed_adjacent_product"),
                H("Signed adjacent product compatibility"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Conjugation at the first row cancels the two minus signs and couples the three single-flip adjacent products to the unflipped adjacent product."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("supplier-bargmann-phase"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Quaternionic/BargmannCurvature.supplier_bargmann_phase"),
                H("Reference ray phase expansion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal relative component expansion in the reference gauge contains one squared conjugate phase; this algebraic endpoint alone is not the full written normalization or uniqueness theorem."))), DescribeRole.Theorem)
        )));
}
