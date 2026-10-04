"""Restore exact flat products without retaining a second complete row.

The products are private mutable lists. Their coordinate order and values
are preserved; consuming them releases each flat coordinate before the next
one is restored into the caller's original coefficient field.
"""


def restore_row_into(answer, products, restore):
    if len(answer) != len(products):
        raise ValueError('flat output dimensions differ')
    for j in range(len(products) - 1, -1, -1):
        answer[j] = restore(products.pop())
    return answer


def restore_tensor_into(answer, left, right, leaf_pair, restore):
    if len(left) != len(right) or len(answer) != 2 * len(left):
        raise ValueError('tensor output dimensions differ')
    for j in range(len(left) - 1, -1, -1):
        x, y = left.pop(), right.pop()
        even, odd = leaf_pair(x, y)
        del x, y
        answer[2 * j] = restore(even)
        del even
        answer[2 * j + 1] = restore(odd)
        del odd
    return answer
