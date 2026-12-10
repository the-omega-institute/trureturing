using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class FaceResidueDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/FaceResidue.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When the face multiplier has residue 2 in a commutative ring and the coordinate residues sum to zero, the backward face reading multiplies the residues by 2 or by -2 with a rotation at each step; for odd moduli it never reaches a vertex or the centre.",
        H("A residue obstruction to finite addresses on a face"),
        Blocks(
            Paragraph(Text(
                "The backward face reading faceStep theta of the mirror-line module takes the corner step (x, y, z) -> (x - y - z, theta y, theta z), or its analogue at the second or third coordinate, when one coordinate is at least the sum of the other two, and otherwise the central step (x, y, z) -> (x + y - z, y + z - x, z + x - y). " +
                "A direction has a finite address when the reading reaches a vertex, where two coordinates vanish, or the centre, where all three are equal. " +
                "This module follows the reading through residues. Let A be a subring of R and phi : A -> k a ring homomorphism into a commutative ring k with phi(theta) = 2. " +
                "If the residues of the coordinates sum to zero, every step multiplies the residue triple by 2, or by -2 together with a cyclic rotation, so the sum stays zero. " +
                "A vertex has all three residues zero and the centre has three equal residues; when 2 is not a zero divisor in k, neither can be reached from a triple that is not of that kind. " +
                "No positivity or order hypothesis is used: the argument does not depend on which branch the reading takes. " +
                "The ring k is any commutative ring, so prime-power moduli such as Z/9 are covered; A is a subring of R because faceStep is defined over R and the coordinates need residues.")),
            Paragraph(Text(
                "For theta = 2 the face reading is the repeated midpoint subdivision, and the theorems below contain the classical fact that its vertices are dyadic points, in the form of a denominator obstruction modulo every odd number. " +
                "The edge analogue for rational constants is the frozen theorem edgeVertex_num_add_den of the edge subdivision module, where the numerator plus the denominator of a vertex is coprime to every odd divisor of 2p - q. " +
                "For theta = 1 the reading is, up to the scaling of coordinates, the Reverse multidimensional continued fraction algorithm studied by Arnoux and Labbe (arXiv:1508.07814): Arnoux-Rauzy steps outside the central cone and the map (x, y, z) -> (-x + y + z, x - y + z, x + y - z) on it; the theorems below do not apply there, since phi(1) = 2 forces 1 = 0 in k. " +
                "No source stating the residue invariant for the parametrised face subdivision was found; the statements are derived in this repository.")),
            Describe.Lean(
                DescribeId.Create("face-residue-rotation"),
                DeclarationHandle.Create(Module + "rot"),
                H("Cyclic rotation of a triple"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "rot (a, b, c) = (c, a, b). The central step acts on residue triples with zero sum as multiplication by -2 followed by one rotation."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("face-residue-evolution"),
                DeclarationHandle.Create(Module + "exists_residue_eq"),
                H("The exact evolution of the residues"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let k be a commutative ring, A a subring of R, phi : A -> k a ring homomorphism, and theta, x, y, z in A with phi(theta) = 2 and phi(x) + phi(y) + phi(z) = 0. " +
                        "For every natural number n there are x', y', z' in A and a natural number j such that n steps of faceStep theta carry (x, y, z) to (x', y', z'), phi(x') + phi(y') + phi(z') = 0, " +
                        "and (phi(x'), phi(y'), phi(z')) = (-1)^j 2^n rot^j (phi(x), phi(y), phi(z)); here j counts the central steps.")),
                    Paragraph(Text(
                        "The proof is induction on n. A corner step at the first coordinate gives (x - y - z, theta y, theta z), which lies in A; since the residues sum to zero, x - y - z has residue 2 phi(x), and the other two residues are multiplied by phi(theta) = 2. " +
                        "The corner steps at the second and third coordinates are the same with the roles exchanged. " +
                        "The central step gives (x + y - z, y + z - x, z + x - y), whose residues are (-2 phi(z), -2 phi(x), -2 phi(y)) when the sum vanishes, that is -2 times one rotation. " +
                        "Both steps keep the residue sum at zero.")),
                    Paragraph(Text(
                        "No hypothesis on 2 in k is needed: the formula holds also when 2 is zero or a zero divisor in k. " +
                        "The hypothesis phi(theta) = 2 cannot be dropped: for theta = 3 and k = Z/5 the direction (3, 1, 1), whose coordinate sum is 5, reaches the centre (3, 3, 3) in three steps, and the equal residues (3, 3, 3) are not of the form (-1)^j 3^3 times a rotation of (3, 1, 1). " +
                        "The zero-sum hypothesis cannot be dropped either: for theta = 2 and k = Z/5 the direction (4, 1, 1) goes to (2, 2, 2) in one step, and (2, 2, 2) is not (-1)^j 2 times a rotation of (4, 1, 1). " +
                        "Both orbits are compile-checked; the checks are not part of the module."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("face-residue-no-vertex"),
                DeclarationHandle.Create(Module + "faceStep_not_isVertex_of_residue"),
                H("Residues that sum to zero and are not all zero never reach a vertex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let k be a commutative ring in which 2 a = 0 implies a = 0, A a subring of R, phi : A -> k a ring homomorphism, and theta, x, y, z in A with phi(theta) = 2, phi(x) + phi(y) + phi(z) = 0, and phi(x), phi(y), phi(z) not all zero. " +
                        "Then for every natural number n, n steps of faceStep theta from (x, y, z) do not give a vertex. " +
                        "By the evolution formula the point after n steps has coordinates x', y', z' in A. At a vertex two of them are 0 in R, hence 0 in A, so two residues vanish and the third equals the residue sum, which is zero. " +
                        "Cancelling the factor (-1)^j 2^n, which is possible because 2 is not a zero divisor, shows that the rotated initial residues vanish, and the rotation only permutes the entries.")),
                    Paragraph(Text(
                        "Each hypothesis is needed. The condition on 2: for k = Z/2, theta = 2 and the direction (1, 1, 0), all other hypotheses hold, and one corner step gives the vertex (0, 2, 0); this is compile-checked. " +
                        "The zero-sum condition: for theta = 2 and k = Z/5 the direction (1, 0, 0) is itself a vertex. " +
                        "The condition that the residues are not all zero: (5, 0, 0) is a vertex whose residues modulo 5 all vanish. " +
                        "The last two are observations at n = 0, compile-checked as well. " +
                        "These checks are not part of the module."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("face-residue-no-centre"),
                DeclarationHandle.Create(Module + "faceStep_not_isCentre_of_residue"),
                H("Residues that sum to zero and are not all equal never reach the centre"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let k be a commutative ring in which 2 a = 0 implies a = 0, A a subring of R, phi : A -> k a ring homomorphism, and theta, x, y, z in A with phi(theta) = 2, phi(x) + phi(y) + phi(z) = 0, and phi(x), phi(y), phi(z) not all equal. " +
                        "Then for every natural number n, n steps of faceStep theta from (x, y, z) do not give the centre. " +
                        "At the centre the coordinates x', y', z' of the evolution formula are equal in R, hence in A, so their residues are equal. " +
                        "The differences of the rotated initial residues are annihilated by (-1)^j 2^n, hence vanish, and undoing the rotation shows that the initial residues are equal.")),
                    Paragraph(Text(
                        "The vertex theorem and this one have different conclusions and different hypotheses, and neither implies the other. " +
                        "The condition on 2: for k = Z/2 and theta = 2 the direction (4, 1, 1) has residues (0, 1, 1), which sum to zero and are not all equal, and one corner step gives the centre (2, 2, 2). " +
                        "The zero-sum condition: for theta = 2 and k = Z/5 the direction (4, 1, 1) has residues not all equal and reaches the centre (2, 2, 2) after one step. " +
                        "The condition that the residues are not all equal: (1, 1, 1) is the centre, and its residues sum to zero modulo 3. " +
                        "These examples are compile-checked; the checks are not part of the module."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("face-residue-integer-form"),
                DeclarationHandle.Create(Module + "faceStep_not_terminal_of_dvd_eval_two"),
                H("An integer criterion: no finite address for directions with sum divisible by m"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let theta be real and m an odd natural number such that m divides g(2) for every integer polynomial g with g(theta) = 0. " +
                        "Let x, y, z be integers with m dividing x + y + z, and not both m | x - y and m | y - z. " +
                        "Then for every natural number n, n steps of faceStep theta from (x, y, z) give neither a vertex nor the centre. " +
                        "The image of evaluation at theta from Z[X] to R is a subring A of R containing theta and the integers. " +
                        "The map g -> g(2) mod m from Z[X] to Z/m kills the kernel of evaluation at theta by hypothesis, so it descends to a ring homomorphism phi : A -> Z/m with phi(theta) = 2 and phi(c) = c mod m for integers c. " +
                        "Since m is odd, 2 is a unit in Z/m. Residues not all congruent are in particular not all zero, so the vertex and centre theorems apply.")),
                    Paragraph(Text(
                        "Each hypothesis is needed. The divisibility hypothesis on theta: for theta = 3 and m = 5 the direction (3, 1, 1) has coordinate sum 5 and coordinates not all congruent, and reaches the centre (3, 3, 3) in three steps. " +
                        "Oddness of m: for m = 2 and theta = 2 every integer polynomial vanishing at 2 has g(2) = 0, the direction (1, 1, 0) has even sum and coordinates not all congruent modulo 2, and one step gives the vertex (0, 2, 0). " +
                        "Divisibility of the sum: for theta = 2 and m = 5 the direction (1, 0, 0) is a vertex. " +
                        "Coordinates not all congruent: (1, 1, 1) is the centre with sum divisible by 3. " +
                        "The hypotheses are satisfiable: for theta = 2 and m = 5 the direction (3, 1, 1) satisfies all of them, so it has no finite address. These examples are compile-checked; the checks are not part of the module.")),
                    Paragraph(Text(
                        "Remark, derived by hand and not proved in the module: if P is a primitive integer polynomial, irreducible over Q, with P(theta) = 0, then by Gauss's lemma every integer polynomial vanishing at theta is an integer multiple of P, so the hypothesis holds for every odd divisor m of P(2). " +
                        "For theta = 1 / lam with lam an algebraic integer whose minimal polynomial f = sum c_i x^i has degree n, P is the reversal of f and P(2) = sum c_i 2^(n - i), an odd integer. " +
                        "For example, for the root lam of x^6 + x^4 - 1 this gives P(2) = -59 up to sign, so the mirror-line direction (57, 1, 1) has no finite address.")),
                    Paragraph(Text(
                        "Not stated here: the one-dimensional analogue for the mirror-line reading mirrorStep, which has no consumer, and the edge analogue, which would extend edgeVertex_num_add_den from rational constants to arbitrary fields."))),
                DescribeRole.Theorem))));
}
