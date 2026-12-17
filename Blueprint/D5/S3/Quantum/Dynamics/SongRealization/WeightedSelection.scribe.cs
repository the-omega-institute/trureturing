using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.SongRealization;

internal sealed class WeightedSelectionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/SongRealization/WeightedSelection.";
    private static readonly LibraryNoteRef Song =
        LibraryNoteRef.Create("D5/L/QuantumRouting/song2026mixedtransfer");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A connected integral skew matrix with a nonempty marked set admits a connected unweighted oriented selection graph at a positive integer time scale.",
        H("Weighted selection in an oriented graph"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("song-weighted-selection"),
                DeclarationHandle.Create(Prefix + "weighted_selection"),
                H("Signed cyclic selection after a Cartesian square"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Song),
                Blocks(
                    Paragraph(Text("Specialize Song’s Lemma 4.1 and Theorem 4.2 to a signed integral matrix B and Cartesian exponent two. In B ⊗ I + I ⊗ B the marked diagonal copies are independent. For each cell with marked neighbors, the absolute weights of its edges to them agree by skew symmetry. Write c for that weight or one when there is no marked neighbor.")),
                    Paragraph(Text("Give a marked cell one vertex and every other cell root size s = rc. An unmarked block uses cyclic labels in ℤ/(r²) with c² copies per label, selecting sums of labels below the integral threshold. A marked block is complete when its quotient edge is present. The degree in each row from u to v obeys dᵤᵥsᵤ = r|Cᵤᵥ|sᵥ for the squared generator C. These positive degrees lift reachability from a marked singleton, and the signed row sums give the normalized intertwiner.")),
                    Paragraph(Text("At time t, marked entries are squares of the base entries at rt. Every other entry in a marked source column is bounded by 1/r using the normalized cell row and unitarity. Since r is at least two, the modulus-one destinations are exactly the selected base destinations at time rt."))),
                DescribeRole.Theorem)),
        []));
}
