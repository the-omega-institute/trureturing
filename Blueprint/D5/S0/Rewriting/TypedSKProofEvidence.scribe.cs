using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKProofEvidenceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKProofEvidence";

    private static DocumentBlock Result(string id, string name, string title, string detail) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{name}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(detail))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A successful finite search computes a typed term and two replay budgets.",
        H("Proof extraction from the finite search"),
        Blocks(
            Paragraph(Text(
                "Read the marked states from older rounds to newer rounds. "
                + "For a hypothesis, take the first position carrying its type. For elimination, "
                + "apply the term for the implication to the term for its antecedent. "
                + "For introduction, locate each premise variable in the extended context by type, "
                + "then remove the first slot by typed abstraction.")),
            Result("term-typing", "extractTerm_typed", "The reconstructed term has the goal type",
                "Abstraction replaces the first slot with the typed identity. Another variable "
                + "moves down one slot and is lifted with K. The two instantiated combinators "
                + "are lifted with K as well. An application uses S at the argument and result types. "
                + "At the root, variable positions are interpreted in the original assumption list."),
            Result("term-search", "extractTerm_iff_search", "A term is extracted exactly on success",
                "The rules recorded in a fresh round refer to prior marks. The table of terms "
                + "therefore contains all the premises when it reconstructs a state. "
                + "The resulting term is checked in the original ordered context."),
            Result("replay", "extract_valid", "The extracted submission is accepted",
                "Both original programs run on the same input frame from their own loaders. "
                + "Each budget includes its first stopping step. The checker must return the "
                + "full code of the goal type, and the normalizer's frame must recover the "
                + "original context and the normal term. Shortening either budget gives "
                + "fuel exhaustion for that program."),
            Result("evidence-search", "extract_iff_search", "Evidence is extracted exactly on success",
                "The search and its reconstruction use finite subformula states. "
                + "For a typed reconstruction, termination of the two original programs enables "
                + "the separate executions that produce replay budgets and a normal term."))));
}
