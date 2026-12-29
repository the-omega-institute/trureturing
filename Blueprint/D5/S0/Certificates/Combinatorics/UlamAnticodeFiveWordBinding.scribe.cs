using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Combinatorics;

internal sealed class UlamAnticodeFiveWordBindingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Certificates/Combinatorics/UlamAnticodeFiveWordBinding.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The lexicographic ranks in the finite certificate are exactly the five-letter permutation words.",
        H("Binding ranks to permutation words"),
        Blocks(
            Paragraph(Text(
                "A rank v in UlamAnticodeFiveCertificate.Vertex (Fin 120) reads the row at "
                + "index v.val in UlamAnticodeFiveCertificate.words. The array has 120 rows, "
                + "so UlamAnticodeFiveCertificate.vertexWord v always reads an existing row. "
                + "Each row has type UlamAnticodeFive.Word (List (Fin 5)). The function "
                + "UlamAnticodeFiveCertificate.word reads a permutation p as the ordered list "
                + "of its values at positions zero through four.")),
            Describe.Lean(DescribeId.Create("word-binding"),
                DeclarationHandle.Create(Prefix + "wordBinding"),
                H("Every rank has the matching permutation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveWordBinding.wordBinding has "
                    + "type UlamAnticodeFiveCertificate.WordBinding. This proposition asserts "
                    + "an equivalence e from Fin 120 to Equiv.Perm (Fin 5) such that for every rank v, "
                    + "UlamAnticodeFiveCertificate.word (e v) = "
                    + "UlamAnticodeFiveCertificate.vertexWord v. Each row contains every symbol "
                    + "exactly once. Sending position i to the letter in slot i therefore defines "
                    + "a permutation whose word agrees with that row entry by entry. Distinct rows "
                    + "give distinct permutations. There are 120 ranks and 5! permutations, so "
                    + "the injection is surjective."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("word-binding-rank-zero"),
                DeclarationHandle.Create(Prefix + "wordBinding_rank_zero"),
                H("Rank zero is the identity permutation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D5.S0.Certificates.Combinatorics.UlamAnticodeFiveWordBinding.wordBinding_rank_zero "
                    + "takes any equivalence e from Fin 120 to Equiv.Perm (Fin 5) satisfying "
                    + "the word equality at every rank and concludes e 0 = Equiv.refl (Fin 5). "
                    + "The zero row is List.finRange 5, so e 0 sends each position to itself."))),
                DescribeRole.Theorem))));
}
