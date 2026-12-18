using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class EdgeHalfDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/EdgeHalf.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In every field, a slope t is a vertex of the edge subdivision with constant 1/2 exactly " +
        "when t * j = 2^k - j for some naturals 0 < j < 2^k and, in characteristic two, t is 0 " +
        "or 1.",
        H("The vertices of an edge at the constant 1/2"),
        Blocks(
            Paragraph(Text(
                "The vertices EdgeVertex lam of the edge subdivision (module EdgeSubdivision) " +
                "are generated from the slope 1 by the left map t -> lam t / (1 + lam t) and the " +
                "right map t -> 1 + t / lam. " +
                "For lam = 1 they are exactly the positive rationals (the frozen theorem " +
                "edgeVertex_one_iff of EdgeSubdivision); for other constants EdgeSubdivision " +
                "gives necessary conditions only. " +
                "This module answers which slopes are vertices at the constant 1/2, in every " +
                "field.")),
            Paragraph(Text(
                "Why 1/2 is special (hand derivation, not compiled in this repository). In the " +
                "coordinate x = 1 / (1 + t), at lam = 1/2 the left map becomes x -> (x + 1) / 2 " +
                "and the right map becomes x -> x / 2, and the root t = 1 becomes x = 1/2. " +
                "Starting from 1/2 and applying the two halvings gives exactly the dyadic points " +
                "j / 2^k of the open unit interval, so the vertices are the slopes t with " +
                "1 + t = 2^k / j for 0 < j < 2^k, that is t j = 2^k - j. " +
                "The constant 1/2 is also the only constant at which the two generating maps " +
                "have a common fixed point: the nonzero fixed point of the left map is (lam - 1) " +
                "/ lam and the fixed point of the right map is lam / (lam - 1); they are equal " +
                "exactly when (lam - 1)^2 = lam^2, that is lam = 1/2, and the common fixed point " +
                "is t = -1, where the coordinate x = 1 / (1 + t) is undefined.")),
            Describe.Lean(
                DescribeId.Create("edge-half-iff"),
                DeclarationHandle.Create(Module + "edgeVertex_half_iff"),
                H("Classification of the vertices at the constant 1/2"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let F be a field and t in F. Then t is a vertex for the constant 2^(-1) " +
                        "if and only if (a) there are natural numbers k and j with 0 < j < 2^k " +
                        "and t j = 2^k - j in F, and (b) 2 != 0 in F, or t = 0, or t = 1. " +
                        "When 2 != 0 the condition (b) is true, and the right-hand side is the " +
                        "existence statement (a) alone. " +
                        "In characteristic two the constant 2^(-1) is 0 under the field " +
                        "convention 0^(-1) = 0; the left map is then constantly 0 and the right " +
                        "map constantly 1, so the vertices are 1 and 0. The existence statement " +
                        "(a) holds there for every t, with k = 2 and j = 2, since t * 2 = 0 = " +
                        "4 - 2. So (b) cannot be dropped: in a field of characteristic two with " +
                        "an element t other than 0 and 1, such as the field with four " +
                        "elements, (a) holds and t is not a vertex (consequence of the compiled " +
                        "theorem plus the one-line computation above; hand derivation, not " +
                        "compiled in this repository).")),
                    Paragraph(Text(
                        "Form of the equation. It is written t j = 2^k - j and not t = (2^k - j) " +
                        "/ j. In a field of positive characteristic the natural number j can be " +
                        "0 in the field, and the quotient form would then need a side condition. " +
                        "The value 2^k - j can vanish as well; then t = 0 satisfies the " +
                        "equation, " +
                        "and 0 is indeed a vertex: it arises from a vertex s with 1 + s / 2 = 0, " +
                        "where the left map divides by zero and gives 0 under the field " +
                        "convention. " +
                        "The parity of j is not restricted: when 2 != 0 an even j can be halved " +
                        "together with k, while in characteristic two the slope 0 has no odd j.")),
                    Paragraph(Text(
                        "Proof (compiled in this module). Forward: induction on the vertex, " +
                        "carrying a pair (k, j). The root has (1, 1). The right map t -> 1 + 2 t " +
                        "takes (k, j) to (k + 1, j). For the left map: if 2 = 0 the image is 0 " +
                        "and (2, 2) works; if 2 != 0 then j != 0 in F, and if moreover 2^k + j " +
                        "!= 0 the image is (2^k - j) / (2^k + j) with the pair (k + 1, 2^k + j); " +
                        "if 2^k + j = 0 the denominator 1 + s / 2 vanishes, the image is 0, and " +
                        "the pair (k + 1, 2^k - j) works because 2^(k+1) - (2^k - j) = 2^k + j = " +
                        "0. " +
                        "The second condition comes from the characteristic-two computation: " +
                        "when 2 = 0 every vertex is 0 or 1 (a private lemma). " +
                        "Reverse, for 2 != 0: induction on k. If j < 2^k, t = 1 + 2 s with s j " +
                        "= 2^k - j, a right child. If j = 2^k, t = 1, the root. If j = 2^k + i " +
                        "with 0 < i < 2^k, then t = 1 when i = 0 in F, and otherwise t is the " +
                        "left child of s = (2^k - i) / i. " +
                        "When 2 = 0, t = 1 is the root and t = 0 is the left child of the root. " +
                        "The two directions for the existence statement are private lemmas " +
                        "consumed by this theorem.")),
                    Paragraph(Text(
                        "Relation to EdgeSubdivision. Over the rationals the forward half " +
                        "follows from the frozen theorems pos_of_edgeVertex and " +
                        "edgeVertex_num_add_den: at lam = 1/2, 2 lam.num - lam.den = 0, which " +
                        "every odd integer divides, so t.num + t.den has no odd prime factor and " +
                        "is a power of 2 (hand derivation). " +
                        "The converse, that all these slopes are vertices, and the statement " +
                        "over " +
                        "every field are what this module adds. " +
                        "The corollary over the rationals, t is a vertex at 1/2 if and only if 0 " +
                        "< t and t.num + t.den = 2^k for some k, is a hand derivation and not a " +
                        "declaration: reducing t = (2^k - j) / j gives numerator plus " +
                        "denominator " +
                        "2^k / gcd(2^k, j). " +
                        "Together with edgeVertex_one_iff this is the second constant with a " +
                        "complete classification.")),
                    Paragraph(Text(
                        "Over prime fields. For each of the 302 odd primes p below 2000, the " +
                        "vertex set at the constant 1/2 in the field with p elements, computed " +
                        "as the closure of 1 under the two maps, is every element except -1 " +
                        "(exact computation outside this repository, not compiled in this " +
                        "repository). This is consistent with the theorem: t j = 2^k - j reads " +
                        "(1 + t) j = 2^k, which has a solution exactly when t != -1.")),
                    Paragraph(Text(
                        "Registration. The registration reads the constant 2^(-1) of the " +
                        "statement as the inverse of the numeral 2. The rejected reading takes " +
                        "the constant 1 instead and fails over the rationals at the slope 2: for " +
                        "the constant 1 the slope 2 = 1 + 1 / 1 is a vertex, while 2 j = 2^k - " +
                        "j, that is 3 j = 2^k, has no solution in natural numbers (compiled in " +
                        "the registration of this theorem)."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Literature. The statement is derived in this repository (repo-derived); no " +
                "novelty is claimed. That the two halvings x -> x / 2 and x -> (x + 1) / 2 " +
                "generate the dyadic points of the unit interval from 1/2 is classical " +
                "bisection; the content here is that EdgeVertex at lam = 1/2 is conjugate to it " +
                "and the statement over every field. " +
                "The module EdgeBackward records, for the (p, q)-Calkin-Wilf tree of Mansour and " +
                "Shattuck, that the Moebius map conjugating it at p = 1/lam, q = lam with the " +
                "two maps of the edge subdivision degenerates at lam = 1/2, where it is " +
                "constant; so that family does not cover this constant. No further sources were " +
                "consulted for this module.")),
            Paragraph(Text(
                "Private lemmas and their consumers: the forward existence lemma, the reverse " +
                "lemma for 2 != 0 and the characteristic-two lemma that every vertex is 0 or 1 " +
                "are each consumed by the classification theorem.")))));
}
