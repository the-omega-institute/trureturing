using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class BalancedRecordCodesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complementary extreme sequences yield an exact prescribed split on a closed infinite-dimensional code.",
        H("Exact prescribed complementary record fractions"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("balanced-record-code"),
                DeclarationHandle.Create("D5/S3/HilbertOperators/BalancedRecordCodes.balanced_record_code"),
                H("Infinite-dimensional exact split and optimal coherent recovery"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Given the complementary bounded receiving maps and their opposite weakly null extreme inputs, prescribe a bulk squared norm fraction q strictly between zero and one. A closed code with an infinite orthonormal family realizes squared norm fractions q and one minus q for all code vectors.")),
                    Paragraph(Text("Use the earlier complementary code theorem to obtain strictly low and high bulk-expectation subspaces. Finite linear constraints in each infinite-dimensional code have a nonzero kernel, so one can recursively attain orthogonality in both the input space and the bulk output. The exact weighted combination of a low and high unit vector then realizes the desired expectation.")),
                    Paragraph(Text("The normalized bulk and record maps are explicit linear isometries. The earlier coherent single-filter criterion provides the two exact contractive decoders and proves their respective positive success probability bounds q and one minus q.")),
                    Paragraph(Text("The construction implements an infinite-rank scalar compression of the positive bulk Gram operator. The operator-theoretic antecedent is Li, Poon and Sze, Higher rank numerical ranges and low rank perturbations of quantum channels (2008), Theorem 5.2, DOI 10.1016/j.jmaa.2008.08.016. The coupled standing radiation model supplies the opposite extreme sequences and complementary balance as physical hypotheses."))),
                DescribeRole.Theorem)
        ), []));
}
