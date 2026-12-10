using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.SongRealization;

internal sealed class CosineWeightsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.";
    private static readonly LibraryNoteRef Song =
        LibraryNoteRef.Create("D5/L/QuantumRouting/song2026mixedtransfer");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rational cosines of pairwise differences yield a common sine scale and a normalized cosine polynomial vanishing on all nonzero marked differences.",
        H("Rational cosines and nonnegative weights"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cosine-weights"),
                DeclarationHandle.Create(Prefix + "CosWeights"),
                H("Rational weights at finitely many frequencies"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Song),
                Blocks(Paragraph(Text("A weight family assigns a rational coefficient to each natural-number frequency and has finite support."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cosine-evaluation"),
                DeclarationHandle.Create(Prefix + "cosEval"),
                H("Evaluation at a real angle"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Song),
                Blocks(Paragraph(Text("At a fixed angle t, the rational-linear map sends a unit weight at frequency n to cos(nt)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cosine-evaluation-sum"),
                DeclarationHandle.Create(Prefix + "cosEval_eq_sum"),
                H("Evaluation as a finite cosine sum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Song),
                Blocks(Paragraph(Text("The evaluation is the sum over the support of each coefficient, cast to the reals, multiplied by its cosine. The orbit construction uses this formula to evaluate its marked amplitudes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("song-arithmetic-and-weights"),
                DeclarationHandle.Create(Prefix + "songArithmeticAndWeights"),
                H("A common sine scale and a cosine polynomial"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Song),
                Blocks(
                    Paragraph(Text("Song’s proof of Theorem 1.1 in §5.3 shows that a nonzero marked sine gives a common sine scale. Its square is positive and rational, and the ratios of the remaining sines to it are rational by the cosine subtraction formula. When every marked sine vanishes, scale one suffices. Chebyshev identities give the corresponding rational data at every harmonic.")),
                    Paragraph(Text("Use Song’s Lemma 5.1 and equation (5.2). For each distinct marked difference choose a harmonic with negative rational cosine. Its normalized cosine factor vanishes at that difference and has nonnegative rational coefficients. Start from (2 + cos t)/3. The product-to-sum identity realizes multiplication as a finite convolution indexed by the sum and absolute difference of frequencies. The coefficients at zero and one stay positive and the total mass is one, including when the marked set consists of zero alone.")),
                    Paragraph(Text("The next module uses the rational harmonic data as entries of the exponential blocks and the zeros as the off-diagonal entries of the marked Gram matrix."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("song-cosine-phase-one"),
                DeclarationHandle.Create(Prefix + "cosEval_normalized_shift"),
                H("Exact phase-one locus of the cosine polynomial"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Song),
                Blocks(
                    Paragraph(Text("Specialize the phase-one case of Song’s Lemma 5.4 to the positive weights at frequencies zero and one supplied by Lemma 5.1. A normalized nonnegative cosine sum has modulus one only if all contributing cosines have the same extremal value. Frequency zero forces the value +1 and frequency one forces the difference of normalized classes to be zero. The converse follows by periodicity."))),
                DescribeRole.Theorem)),
        []));
}
