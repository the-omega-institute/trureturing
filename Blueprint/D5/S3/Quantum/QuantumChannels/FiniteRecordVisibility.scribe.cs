using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels;

internal sealed class FiniteRecordVisibilityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/QuantumChannels/FiniteRecordVisibility.";
    private static readonly LibraryNoteRef Wang =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/wang2026quantumtimeseries");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A unitary Heisenberg eigenmode controls visibility in the complete repeated-instrument record.",
        H("Finite-record visibility with an untouched reference"),
        Blocks(
            Node("wordRecord", "Joint record and reference",
                "For a normalized Kraus family and a joint density input, each fine word "
                + "acts on memory while the reference is untouched. Its subnormalized reference "
                + "state contributes to the diagonal block at the chosen record label. Recording "
                + "each letter's outcome retains the entire observed word. A coarser label retains "
                + "a function of that word. Coordinate zero of the fine word is the latest step.",
                DescribeRole.Definition),
            Node("word_record_residual_visibility", "Visibility from a one-step residual",
                "If the operator-norm residual of a unitary U for a scalar lambda is at most epsilon, "
                + "contractivity and the iterate recurrence bound the n-step residual by epsilon "
                + "times the sum of the first n powers of the modulus of lambda. Stack the fine Kraus "
                + "words to form an isometry. The two placements of U give purified outputs whose "
                + "overlap modulus is at least the modulus of lambda to the nth power minus that "
                + "residual allowance, clipped below at zero. Tracing out memory and the purification "
                + "and reading the classical word contracts trace distance. The final-memory unitary "
                + "leaves the observed word and retained reference invariant. Half the trace norm of "
                + "the record difference is at most the square root of one minus the squared overlap bound. "
                + "At zero residual the bound becomes the square root of one minus the modulus of "
                + "lambda to the power 2n. The result uses the driven Heisenberg map of the same "
                + "instrument at each step. Wang's Theorem VI.9 concerns exact invisibility in the "
                + "preserved-block setting. The classification in Section IX(ii) remains open.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string name, string title, string text, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Wang), Blocks(Paragraph(Text(text))), role);
}
