using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class PostponeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"One scale is all scales\": constants are postponed", H("The paper, section \"One scale is all scales\": constants are postponed"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Postpone.lem_postpone"),
                H("lem_postpone"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Lemma lem:postpone.** \"Let all runs of a program p on an argument halt, the accepting ones within T < 2^J steps and with names among the leaves of a binary trie with Q′ nodes and height η; let its leaves stand for powers λ_1, λ_2, … Its value is ∑_e λ^e sum(z_e) over the vectors e with one entry in {0, …, 2^J−1} for every leaf, where the instance z_e accepts exactly the runs of p whose bill uses each name the prescribed number of times. It is plain within O(T(J + η + 1) + Q′J) steps, and its size is that of p and the argument plus O(Q′J).\" The trie is L and L.budg J lists the exponent vectors e with their λ^e. \"Accepts exactly\": the accepting runs of z_e, in their order, are those of p with ok e bill (every counter of e is 0 after the bill), with the same weights; pv(z_e) is therefore the sum of these weights.")))))));
}
