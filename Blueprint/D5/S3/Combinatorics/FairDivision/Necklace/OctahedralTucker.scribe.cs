using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision.Necklace;

internal sealed class OctahedralTuckerDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Words/alonetal2026fairnecklaces");
    private static readonly LibraryNoteRef ClassicalLemmaSource =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/chenvanderholstwang2026highchromatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Odd labellings with fewer magnitudes than coordinates have a complementary comparable pair.",
        H("Octahedral Tucker lemma by parity"),
        Blocks(
            Paragraph(Text("Under the assumption of no complementary comparable labels, order the labels of each full north chain by magnitude. Count incidences with positively alternating faces after removing one rank. Deletion parity counts alternating north chains. The missing-rank completion counts leave only the positively alternating equatorial faces modulo two.")),
            Paragraph(Text("Sign reversal pairs opposite full chains. The positive representative of each alternating pair gives a bijection to alternating north chains in the next lower dimension after restricting to the equator. The one-dimensional count starts the induction at one. In dimension d an alternating full chain needs d different magnitudes.")),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-vertex"),
                DeclarationHandle.Create(Module + ".Vertex"),
                H("Vertex"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A nonempty consistent signed word, ordered by inclusion of signed positions."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-finite-label"),
                DeclarationHandle.Create(Module + ".FiniteLabel"),
                H("Finite label"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A zero-based magnitude from Fin m and a Boolean sign. The corresponding positive magnitude is the index plus one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-labelling"),
                DeclarationHandle.Create(Module + ".Labelling"),
                H("Labelling"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Assign one finite signed label to every vertex in the given dimension."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-opposite"),
                DeclarationHandle.Create(Module + ".opposite"),
                H("Opposite"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Preserve the magnitude and negate the sign."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-opposite-opposite"),
                DeclarationHandle.Create(Module + ".opposite_opposite"),
                H("Opposite opposite"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Taking the opposite label twice recovers the label."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-flip-word"),
                DeclarationHandle.Create(Module + ".flipWord"),
                H("Flip word"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Flip every sign in the finite signed set."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-mem-flip-word"),
                DeclarationHandle.Create(Module + ".mem_flip_word"),
                H("Mem flip word"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Membership in the flipped word is equivalent to membership of the opposite signed position in the original word."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-flip-word-flip-word"),
                DeclarationHandle.Create(Module + ".flip_word_flip_word"),
                H("Flip word flip word"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Flipping all signs twice recovers the original signed word."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-antipode"),
                DeclarationHandle.Create(Module + ".antipode"),
                H("Antipode"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Flip all signs of a nonempty consistent signed word."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-odd"),
                DeclarationHandle.Create(Module + ".Odd"),
                H("Odd"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An antipodal pair receives opposite labels."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-no-complement"),
                DeclarationHandle.Create(Module + ".NoComplement"),
                H("No complement"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("No comparable pair of words receives opposite labels."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-restrict-labelling"),
                DeclarationHandle.Create(Module + ".restrictLabelling"),
                H("Restrict labelling"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Restrict the labelling to the equator where the last coordinate is unassigned."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-full-chain"),
                DeclarationHandle.Create(Module + ".FullChain"),
                H("Full chain"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A nested chain of consistent words with one word at each rank from zero through the full dimension."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-alternating-north"),
                DeclarationHandle.Create(Module + ".AlternatingNorth"),
                H("Alternating north"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The north full chains whose labels in magnitude order alternate."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-positive-boundary"),
                DeclarationHandle.Create(Module + ".PositiveBoundary"),
                H("Positive boundary"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The equatorial faces with positively alternating labels."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-positive-boundary-equiv"),
                DeclarationHandle.Create(Module + ".positiveBoundaryEquiv"),
                H("Positive boundary equiv"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For an odd labelling, the positively alternating equatorial faces correspond bijectively to the alternating north chains of the restricted labelling."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-card-positive-boundary"),
                DeclarationHandle.Create(Module + ".card_positive_boundary"),
                H("Card positive boundary"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For an odd labelling in dimension at least two, the positively alternating equatorial face count equals the alternating north-chain count in the restricted labelling."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-face"),
                DeclarationHandle.Create(Module + ".Face"),
                H("Face"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A north chain with one positive rank missing, together with the missing rank."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-hemisphere-double-count"),
                DeclarationHandle.Create(Module + ".hemisphere_double_count"),
                H("Hemisphere double count"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("With no complementary comparable labels, the alternating north-chain and positively alternating boundary-face counts agree modulo two."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-alternating-north-parity"),
                DeclarationHandle.Create(Module + ".alternating_north_parity"),
                H("Alternating north parity"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("In every positive dimension the alternating north-chain count is odd under oddness and the no-complement assumption."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octahedral-tucker-exists-complementary-pair"),
                DeclarationHandle.Create(Module + ".exists_complementary_pair"),
                H("Exists complementary pair"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(ClassicalLemmaSource),
                Blocks(Paragraph(Text(
                    "In dimension d > 0, any odd labelling by d−1 magnitudes has a comparable pair with the same magnitude and opposite signs. "
                    + "For d ≥ 2 this is the classical octahedral Tucker lemma. In dimension one, the singleton positive word is a vertex and the label set is empty, so no labelling exists. "
                    + "The Lean proof uses the hemisphere incidence parity argument above."))),
                DescribeRole.Theorem))));
}
