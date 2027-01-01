using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms;
internal sealed class RationalCpsdGramNormalizationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuadraticForms/RationalCpsdGramNormalization.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "RationalCpsdGramNormalization", H("Actual rational CPSD Gram normalization"), Blocks(
            Paragraph(Text("The cone-level and promised-real CPSD separations require literal traced Gram zero-norm relations, positive-semidefinite orthogonal contacts and normalization on a rational common support. This module proves those actual matrix identities over Q with the repository real-matrix embedding and the invertible-support normalization. Choosing the rational supported basis, edge and triangular holonomy recovery, weighted Gram constructions and undecidability remain written-level; no complete native cone separation is claimed.")),
            Describe.Lean(DescribeId.Create("rational-square-trace-zero"), DeclarationHandle.Create(Prefix + "rational_square_trace_zero"),
                H("A zero squared trace of a rational symmetric matrix forces the matrix to vanish"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A zero squared trace of a rational symmetric matrix forces the matrix to vanish."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("combination"), DeclarationHandle.Create(Prefix + "combination"),
                H("Actual finite rational matrix combination"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual finite rational matrix combination."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("combination-square-trace"), DeclarationHandle.Create(Prefix + "combination_square_trace"),
                H("Exact trace square from pairwise Gram entries"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact trace square from pairwise Gram entries."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("combination-transpose"), DeclarationHandle.Create(Prefix + "combination_transpose"),
                H("Symmetry of the actual matrix combination"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Symmetry of the actual matrix combination."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gram-zero-relation"), DeclarationHandle.Create(Prefix + "gram_zero_relation"),
                H("Zero Gram norm recovers a literal rational matrix identity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Zero Gram norm recovers a literal rational matrix identity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-complements"), DeclarationHandle.Create(Prefix + "normalized_complements"),
                H("Complementary zero product factors normalize to mutually annihilating idempotents"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Complementary zero product factors normalize to mutually annihilating idempotents."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-symmetric-complements"), DeclarationHandle.Create(Prefix + "normalized_symmetric_complements"),
                H("Invertible rational symmetric common support gives symmetric complementary projections"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Invertible rational symmetric common support gives symmetric complementary projections."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-trace-rational-psd"), DeclarationHandle.Create(Prefix + "zero_trace_rational_psd"),
                H("Zero trace contact of actual rational PSD factors implies zero product"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Zero trace contact of actual rational PSD factors implies zero product."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rat-psd-transpose"), DeclarationHandle.Create(Prefix + "rat_psd_transpose"),
                H("Symmetry descends through the actual rational to real matrix map"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Symmetry descends through the actual rational to real matrix map."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rational-gram-complement-recovery"), DeclarationHandle.Create(Prefix + "rational_gram_complement_recovery"),
                H("Actual traced Gram and PSD assumptions recover rational complementary projections"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual traced Gram and PSD assumptions recover rational complementary projections."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("axis-orthogonality"), DeclarationHandle.Create(Prefix + "axis_orthogonality"),
                H("All vanishing off-diagonal trace contacts imply pairwise zero products"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All vanishing off-diagonal trace contacts imply pairwise zero products."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-axes"), DeclarationHandle.Create(Prefix + "normalized_axes"),
                H("A finite rational PSD axis family normalizes to an orthogonal resolution of identity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A finite rational PSD axis family normalizes to an orthogonal resolution of identity."))), DescribeRole.Theorem)
        )));
}
