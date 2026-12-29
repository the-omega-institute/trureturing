using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Combinatorics;

internal sealed class UlamAnticodeFiveClassificationDocument : IScribeDocumentDefinition
{
    private const string WordModel = "D5/S0/Certificates/Combinatorics/UlamAnticodeFive";
    private const string Certificate = "D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate";
    private const string Prefix = "D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Given a word-preserving bijection between ranks and permutations, the anchored certificate bounds admissible five-symbol families by eighteen.",
        H("From permutation families to certified targets"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ulam-five-word-embedding"),
                DeclarationHandle.Create(Prefix + "wordEmbedding"),
                H("Reading permutations as words"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Read each permutation in position order. Equality of the resulting words "
                    + "gives equality at every position, so this map is injective and its "
                    + "finite-set image preserves cardinality."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ulam-five-admissible-map-word"),
                DeclarationHandle.Create(Prefix + "admissible_map_word"),
                H("Admissibility in the word model"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If a permutation family is admissible, its image under the word embedding "
                    + "is word-admissible. Each word rearranges the identity. The length-three "
                    + "subsequence condition carries over for distinct members, and a word's "
                    + "first three symbols witness the condition for a pair of equal members. "
                    + "For each ordered triple, a permutation omitting it supplies a word "
                    + "omitting it. Every word "
                    + "center rearranging the identity comes from a permutation, so the "
                    + "length-four exclusion transfers at every such center."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ulam-five-anchored-rank-family"),
                DeclarationHandle.Create(Prefix + "anchoredRankFamily"),
                H("The ranks of a word family"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Given a finite word family G, select precisely the ranks whose stored "
                    + "words belong to G. This is the finite family submitted to the certificate."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ulam-five-map-anchored-rank-family"),
                DeclarationHandle.Create(Prefix + "map_anchoredRankFamily"),
                H("Recovering a valid word family from its ranks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix a bijection from ranks to permutations that agrees with the "
                    + "stored word at each rank. If every word in G rearranges "
                    + "the identity, select all ranks whose stored words belong to G. Mapping "
                    + "these ranks by the bijection and then reading the words recovers G. "
                    + "Every selected rank reads into G by construction, and every member of G "
                    + "comes from a permutation and hence from a rank. Injectivity preserves size."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ulam-five-anchored-word-coverage"),
                DeclarationHandle.Create(Prefix + "anchored_word_coverage"),
                H("Coverage for a large anchored word family"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a bijection from ranks to permutations that agrees with the "
                        + "stored word at each rank. Let G be word-admissible, contain the identity, "
                        + "and have at least eighteen members. Its rank set has the same size, "
                        + "contains zero, and is a clique by the length-three subsequence test.")),
                    Paragraph(
                        Text("The ten cylinder codes come from the identity's triples. The decimal "
                            + "code is injective on triples, so a word omitting such a triple "
                            + "gives a rank outside its cylinder. Apply "),
                        Ref(Certificate + ".anchored_coverage"),
                        Text(" with the kernel acceptance proof to obtain size eighteen for G "
                            + "and target membership for its rank set."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ulam-five-anchored-target"),
                DeclarationHandle.Create(Prefix + "anchored_target_of_admissible"),
                H("An admissible permutation family reaches a target after relabelling"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(
                    Text("Assume "),
                    Ref(Certificate + ".WordBinding"),
                    Text(" and let F be an admissible permutation family of size at least "
                        + "eighteen. Embed F as words and use "),
                    Ref(WordModel + ".exists_anchored_relabel"),
                    Text(" to send a member to the identity. Both steps preserve size and "
                        + "carry admissibility forward. Coverage gives size eighteen for F "
                        + "and shows that the ranks of the relabelled word family form a listed target."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ulam-five-conditional-upper-bound"),
                DeclarationHandle.Create(Prefix + "upper_bound"),
                H("The upper bound given the rank correspondence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Assuming WordBinding, every admissible permutation family has size at "
                    + "most eighteen. A family below eighteen already satisfies the bound. "
                    + "At or above eighteen, the anchored target theorem forces its size to equal eighteen."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(WordModel)),
            DocumentEdge.Dependency.Create(GidRef.Create(Certificate))
        ]));
}
