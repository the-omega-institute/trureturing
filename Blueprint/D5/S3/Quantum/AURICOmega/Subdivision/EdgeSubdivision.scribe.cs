using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class EdgeSubdivisionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/EdgeSubdivision.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Among rational constants lam, the binary edge subdivision reaches every positive rational slope exactly when lam = 1.",
        H("Which subdivision constants reach every rational slope"),
        Blocks(
            Paragraph(Text(
                "Fix a constant lam in a field F. Starting from the slope 1, each slope t has two children, the left child lam t / (1 + lam t) and the right child 1 + t / lam. " +
                "The slopes obtained in finitely many steps are the vertices of the edge subdivision with constant lam. " +
                "For lam = 1 the two maps are those of the Calkin-Wilf tree. The results below determine, among rational constants, exactly which ones reach every positive rational slope.")),
            Describe.Lean(
                DescribeId.Create("edge-vertex"),
                DeclarationHandle.Create(Module + "EdgeVertex"),
                H("Vertices of the edge subdivision"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "EdgeVertex lam is the least predicate on F that holds at 1 and is closed under t -> lam t / (1 + lam t) and t -> 1 + t / lam. " +
                    "Division follows the field convention x / 0 = 0, so the definition is total; for a positive constant in an ordered field every denominator that occurs is positive."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("edge-vertex-positive"),
                DeclarationHandle.Create(Module + "pos_of_edgeVertex"),
                H("Vertices of a positive constant are positive"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let F be a linearly ordered field and 0 < lam. Every vertex t satisfies 0 < t. " +
                    "The root is 1, and both maps send positive slopes to positive slopes. " +
                    "The hypothesis cannot be dropped: for lam = -1 the left child of 1 is -1 / 0 = 0 under the field convention."))),
                DescribeRole.Lemma),
            Describe.Lean(
                DescribeId.Create("edge-vertex-above-fixed-point"),
                DeclarationHandle.Create(Module + "lt_of_edgeVertex"),
                H("Every vertex lies above the fixed point of the left map"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let F be a linearly ordered field and 0 < lam. Every vertex t satisfies (lam - 1) / lam < t. " +
                        "For lam != 1 the point c = (lam - 1) / lam is the fixed point other than 0 of the map s -> lam s / (1 + lam s); for lam = 1 it is the fixed point 0. " +
                        "The proof is by induction. The root satisfies c < 1. A right child is 1 + s / lam > 1 > c. " +
                        "For a left child, c < s gives lam s > lam - 1, hence 1 + lam s > lam > 0, and lam s / (1 + lam s) > c is equivalent to lam s > lam - 1 after clearing the positive denominators.")),
                    Paragraph(Text(
                        "For lam > 1 the bound is positive, so no slope in the interval (0, (lam - 1) / lam] is a vertex; in particular (lam - 1) / lam itself is not a vertex. " +
                        "For lam <= 1 the bound is at most 0 and the preceding lemma is the sharper statement. " +
                        "For lam >= 1 the iterated left children of 1 decrease to (lam - 1) / lam, so the bound is the infimum of the vertices; for 0 < lam < 1 the infimum is 0. Neither infimum statement is formalized here. " +
                        "In any Archimedean ordered field with lam > 1, a rational strictly between 0 and (lam - 1) / lam is a positive rational slope that is not a vertex; this is a direct consequence of the theorem and is not stated separately."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-vertex-one"),
                DeclarationHandle.Create(Module + "edgeVertex_one_iff"),
                H("For constant one the vertices are exactly the positive rationals"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/PrimeForms/calkinwilf2000recounting")),
                Blocks(
                    Paragraph(Text(
                        "Over the rationals, EdgeVertex 1 t holds if and only if 0 < t. " +
                        "One direction is the positivity lemma. For the other, the frozen routing reconstruction of the rational observer modules gives that every positive rational x equals attain w 1 for the routing word w of x, " +
                        "where each letter applies x -> x + 1 or x -> x / (1 + x). For lam = 1 these are the right and left maps, so induction on the word carries the root 1 to x.")),
                    Paragraph(Text(
                        "This is the classical fact that the Calkin-Wilf tree, generated from 1 by x -> x / (1 + x) and x -> 1 + x, contains every positive rational; the literature source is Calkin and Wilf, and the proof reuses the frozen routing result. " +
                        "The predicate records only reachability; the uniqueness of the path to each rational is not formalized."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-vertex-num-den"),
                DeclarationHandle.Create(Module + "edgeVertex_num_den"),
                H("The reduced form of a vertex modulo the denominator of the constant"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be a rational with reduced form p / q. Every vertex t has reduced denominator coprime to q, and q divides t.num - t.den. No hypothesis is needed: for q = 1 both conditions hold trivially. " +
                        "For q != 1 write vertices as y / x with integers such that x is coprime to q and q divides y - x. The root is 1 / 1. " +
                        "On integer pairs the two maps act by (x, y) -> (q x + p y, p y) and (x, y) -> (p x, p x + q y). " +
                        "With y = x + q k the new first entries are p x + q (x + p k) and p x, both coprime to q since p is, and the new differences are -q x and q y. " +
                        "Reducing y / x to t.num / t.den divides both entries by a common factor coprime to q, which preserves the two conditions.")),
                    Paragraph(Text(
                        "The modulus cannot be raised to q squared: after one left step the difference is -q x with x coprime to q. " +
                        "For each prime l dividing q the statement gives a representation y / x with l not dividing x and l dividing y - x. " +
                        "Taking t = 2, whose numerator minus denominator is 1, shows that 2 is a vertex only when q = 1. " +
                        "The conditions are necessary, not sufficient: for lam = 2 one has q = 1, so both hold for every t, while the slope 2 is not a vertex, because a vertex greater than 1 is a right child and the right preimage 2 (2 - 1) of 2 is 2 itself; this argument is by hand and is not formalized, and the next theorem excludes 2 as well. " +
                        "No characterization of the vertices is formalized here."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-vertex-num-add-den"),
                DeclarationHandle.Create(Module + "edgeVertex_num_add_den"),
                H("The numerator plus the denominator of a vertex modulo odd divisors of 2p - q"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be a rational with reduced form p / q, and let d be an odd integer dividing 2p - q. Every vertex t has t.num + t.den coprime to d. " +
                        "Write vertices as y / x with integers such that x t = y and x + y is coprime to d. The root is 1 / 1 with x + y = 2, coprime to the odd d. " +
                        "On integer pairs the two maps act by (x, y) -> (q x + p y, p y) and (x, y) -> (p x, p x + q y), and the new sums are q (x + y) + (2p - q) y and q (x + y) + (2p - q) x. " +
                        "The divisor d is coprime to q, since a common prime factor would be odd and divide 2p, hence p. As d divides 2p - q, both new sums are coprime to d. " +
                        "Two degenerate steps use the field convention x / 0 = 0: when 1 + lam s = 0 the left child is 0, represented by the pair (1, 0), and when lam = 0 the right child is 1. " +
                        "Reducing y / x to t.num / t.den divides x + y by an integer factor, which preserves coprimality to d. " +
                        "In residue terms: modulo an odd prime dividing 2p - q the constant is 1/2, both maps are invertible and fix the residue -1, and the root 1 is not -1.")),
                    Paragraph(Text(
                        "The hypothesis that d is odd cannot be dropped: for lam = 1/2 one has 2p - q = 0, and d = 2 fails at the root, whose numerator plus denominator is 2. " +
                        "When q is odd, 2p - q is itself odd, so d = 2p - q is allowed. For lam = 1/2 every odd d is allowed, so the numerator plus the denominator of every vertex is a power of 2; with the positivity of the vertices this is a direct consequence of the theorem and is not stated separately. " +
                        "For a negative integer lam = -n with n >= 1 the modulus is -(2n + 1), so the positive slope 2n, whose numerator plus denominator is 2n + 1, is not a vertex; this instance is used in the proof of the theorem below and is not stated separately. " +
                        "Together with the preceding theorem and the lower bound, the condition is necessary, not sufficient: for lam = 2 the slope 3 satisfies all of them, " +
                        "but a vertex greater than 1 is a right child, the right preimage of t is 2 (t - 1), and starting from 3 these preimages increase without bound and never reach the root. " +
                        "This last argument is by hand and is not formalized. " +
                        "For lam = -2 and lam = -3 an exact search over fractions with numerator and denominator at most 2000 in absolute value reached every positive reduced fraction with numerator and denominator at most 12 whose numerator plus denominator is not divisible by 5, respectively 7. " +
                        "Whether this holds for all positive rationals is not settled, and no characterization of the vertices is formalized here."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-vertex-all-positive"),
                DeclarationHandle.Create(Module + "all_pos_edgeVertex_iff"),
                H("Only the constant one reaches every positive rational slope"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be a rational. Every positive rational is a vertex if and only if lam = 1. " +
                        "For lam = 1 this is the characterization above. If the reduced denominator of lam is not 1, the slope 2 is missed by the reduced-form condition. " +
                        "For lam = 0, under the field convention x / 0 = 0 the vertices are only 0 and 1, so 2 is missed. " +
                        "For an integer lam > 1 the positive slope (lam - 1) / lam is missed, since every vertex lies strictly above it. " +
                        "For a negative integer lam = a the positive slope -2a is missed: its numerator plus denominator is -(2a - 1), which is not coprime to the odd modulus 2a - 1 because the absolute value of 2a - 1 is at least 3.")),
                    Paragraph(Text(
                        "No hypothesis on the rational constant is needed: the four cases above cover every rational other than 1. " +
                        "The restriction to rational constants is necessary: over the reals, the constant lam = (sqrt 5 - 1) / 2 reaches every positive rational slope by a hand computation that is not formalized."))),
                DescribeRole.Theorem))));
}
